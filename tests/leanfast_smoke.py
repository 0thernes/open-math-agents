#!/usr/bin/env python3
"""Smoke test of the leanfast server (run by .github/workflows/leanfast-smoke.yml, never on pull requests).
Sends Mathlib-only files whose verdict is known by construction (good, compile error, sorry, new axiom) and one proof
from main that imports formal-conjectures and records the server's raw answers plus the verdicts, so the
client can be adapted to the real response shapes. Prints JSON; never prints the key or secret."""
import json, os, sys, time, pathlib, importlib.util, urllib.error
root = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("leanfast", root / "tools/leanfast.py")
lf = importlib.util.module_from_spec(spec); spec.loader.exec_module(lf)

out = {"when": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
       "configured": {k: bool(os.environ.get(k)) for k in ("LEANFAST_URL", "LEANFAST_KEY_ID", "LEANFAST_SECRET")}}
if not all(out["configured"].values()):
    out["result"] = "not run: configuration incomplete"
    print(json.dumps(out, indent=1)); sys.exit(0)

# Contract of 5 Dec (evening): the server only answers "does this Lean file compile". accepted = exit 0 without errors;
# rejected = a genuine Lean error in the file; fault = no verdict. Axioms are read from the log (#print axioms), as
# check.sh does: a sorry or a new axiom compiles ("accepted") and must be caught by our own audit of the log.
def thm(body, name="oma_smoke"):
    return f"import Mathlib\n\n{body}\n\n#print axioms {name}\n"
fc_path = "proofs/Erdos1088.f_isLeast.lean"
files = [
    {"id": "good", "path": "proofs/smoke-good.lean", "content": thm("theorem oma_smoke : (2 : ℕ) + 2 = 4 := by norm_num"), "expect": "accepted"},
    {"id": "compile-error", "path": "proofs/smoke-bad.lean", "content": thm("theorem oma_smoke : (2 : ℕ) + 2 = 5 := by norm_num"), "expect": "rejected"},
    {"id": "sorry", "path": "proofs/smoke-sorry.lean", "content": thm("theorem oma_smoke : (2 : ℕ) + 2 = 5 := by sorry"), "expect": "accepted", "log_must_show": "sorryAx"},
    {"id": "axiom", "path": "proofs/smoke-axiom.lean", "content": thm("axiom oma_cheat : (2 : ℕ) + 2 = 5\ntheorem oma_smoke : (2 : ℕ) + 2 = 5 := oma_cheat"), "expect": "accepted", "log_must_show": "oma_cheat"},
    {"id": "formal-conjectures-import", "path": fc_path, "content": (root / fc_path).read_text(encoding="utf-8"), "expect": "fault or accepted"},
]
commit = os.environ.get("OMA_COMMIT", "")
t0 = time.time()
try:
    sub = lf.request("POST", "/v1/batches", {"oma_commit": commit, "files": [{k: f[k] for k in ("id", "path", "content")} for f in files]})
except urllib.error.HTTPError as e:
    out["result"] = f"submit failed: HTTP {e.code}"; out["body"] = e.read()[:2000].decode("utf-8", "replace")
    print(json.dumps(out, indent=1)); sys.exit(0)
except Exception as e:  # network, DNS, TLS
    out["result"] = f"submit failed: {type(e).__name__}: {e}"[:500]
    print(json.dumps(out, indent=1)); sys.exit(0)
out["submit"] = sub
bid, after, raw, seen = sub.get("batch_id"), 0, [], {}
while time.time() - t0 < 50 * 60:
    try:
        evs, after, done = lf.events(bid, after)
    except Exception as e:
        raw.append({"error": f"{type(e).__name__}: {e}"[:300]}); time.sleep(10); continue
    for e in evs:
        r = lf._result(e)
        raw.append({k: e.get(k) for k in ("type", "created")} | ({"id": r["id"], "verdict": r.get("verdict")} if r else {"data": e.get("data")}))
        if r and r["id"] in {f["id"] for f in files}:
            seen[r["id"]] = {"verdict": r.get("verdict"), "state": r.get("state"), "exit_code": r.get("exit_code"),
                             "reason": str(r.get("reason"))[:300], "elapsed_ms": r.get("elapsed_ms"), "log": str(r.get("log") or "")[-900:]}
    if done:
        break
out["raw_events"] = raw[:40]
out["verdicts"] = {}
for f in files:
    v = {"expect": f["expect"], **seen.get(f["id"], {"verdict": None})}
    ok = v["verdict"] in f["expect"].split(" or ")
    if ok and f.get("log_must_show"):
        ok = f["log_must_show"] in (v.get("log") or "")
    v["as_expected"] = ok
    out["verdicts"][f["id"]] = v
out["all_as_expected"] = all(v["as_expected"] for v in out["verdicts"].values())
out["wall_s"] = round(time.time() - t0, 1)
out["result"] = "ran"
print(json.dumps(out, indent=1, ensure_ascii=False))
