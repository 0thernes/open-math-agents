#!/usr/bin/env python3
"""Smoke test of the leanfast server (run by .github/workflows/leanfast-smoke.yml, never on pull requests).
Sends a merged proof from main (mo-72124) as is and with a compile error / a sorry / a new axiom appended, one more
merged proof importing formal-conjectures, and one file under a non-repo path (lint fault expected); records the server's raw answers plus the verdicts, so the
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

# Contract of 5 Dec (late evening): the server answers "does this Lean file compile", after running main's tools/lint.py
# (lint failure = "fault" with reason "lint: ..."). Each file carries its real repo path (a label for lint; the server
# never fetches our repo). accepted = exit 0 without errors; rejected = a genuine Lean error; fault = no verdict.
# A sorry or a new axiom compiles ("accepted", warning in the log): our own axiom audit must catch those. The server
# uses Lean's default options (autoImplicit on), unlike check.sh (formal-conjectures leanOptions).
good_path, fc_path = "proofs/mo-72124.lean", "proofs/Erdos1088.f_isLeast.lean"
good = (root / good_path).read_text(encoding="utf-8")
def add(body):
    return good.rstrip("\n") + "\n\n" + body + "\n"
files = [
    {"id": "good", "path": good_path, "content": good, "expect": "accepted"},
    {"id": "compile-error", "path": good_path, "content": add("example : (2 : ℕ) + 2 = 5 := by norm_num"), "expect": "rejected"},
    {"id": "sorry", "path": good_path, "content": add("theorem oma_smoke_sorry : (2 : ℕ) + 2 = 5 := by sorry\n#print axioms oma_smoke_sorry"),
     "expect": "accepted or fault", "log_must_show_if_accepted": "sorryAx"},
    {"id": "axiom", "path": good_path, "content": add("axiom oma_cheat : (2 : ℕ) + 2 = 5\ntheorem oma_smoke_ax : (2 : ℕ) + 2 = 5 := oma_cheat\n#print axioms oma_smoke_ax"),
     "expect": "accepted or fault", "log_must_show_if_accepted": "oma_cheat"},
    {"id": "formal-conjectures-import", "path": fc_path, "content": (root / fc_path).read_text(encoding="utf-8"), "expect": "accepted"},
    {"id": "unknown-path", "path": "Main.lean", "content": good, "expect": "fault"},
]
# Signature probe (5 Dec: the first live run got 401 "bad signature"). An authenticated GET of a batch that does not
# exist answers 401 on a bad signature and something else (404) on a good one. Tries both key modes; reports only
# metadata about the secret (length, hex or not, surrounding whitespace), never the secret itself.
raw_secret = os.environ.get("LEANFAST_SECRET", "")
st = raw_secret.strip()
out["secret_shape"] = {"len": len(st), "is_hex": all(c in "0123456789abcdefABCDEF" for c in st) and len(st) % 2 == 0,
                       "had_surrounding_whitespace": raw_secret != st, "key_id_len": len(os.environ.get("LEANFAST_KEY_ID", "").strip())}
out["probe"] = {}
for mode in (["raw", "hex"] if out["secret_shape"]["is_hex"] else ["raw"]):
    os.environ["LEANFAST_KEY_MODE"] = mode
    try:
        lf.request("GET", "/v1/batches/oma-signature-probe/events?after=0&wait=0", timeout=30)
        out["probe"][mode] = "200"
    except urllib.error.HTTPError as e:
        out["probe"][mode] = f"HTTP {e.code}: {e.read()[:200].decode('utf-8', 'replace')}"
    except Exception as e:
        out["probe"][mode] = f"{type(e).__name__}: {e}"[:200]
good_modes = [m for m, v in out["probe"].items() if not v.startswith("HTTP 401")]
os.environ["LEANFAST_KEY_MODE"] = good_modes[0] if good_modes else "raw"
out["key_mode_used"] = os.environ["LEANFAST_KEY_MODE"]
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
    if ok and v["verdict"] == "accepted" and f.get("log_must_show_if_accepted"):
        ok = f["log_must_show_if_accepted"] in (v.get("log") or "")
    v["as_expected"] = ok
    out["verdicts"][f["id"]] = v
out["all_as_expected"] = all(v["as_expected"] for v in out["verdicts"].values())
out["wall_s"] = round(time.time() - t0, 1)
out["result"] = "ran"
print(json.dumps(out, indent=1, ensure_ascii=False))
# rerun 2026-12-05T22:36:18Z
