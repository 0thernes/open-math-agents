#!/usr/bin/env python3
"""Smoke test of the leanfast server (run by .github/workflows/leanfast-smoke.yml, never on pull requests).
Sends four files whose verdict is known by construction (one accepted proof from main, then the same proof with a
compile error, with a sorry, and with a new axiom) and records the server's raw answers plus the verdicts, so the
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

path = "proofs/Erdos1088.f_isLeast.lean"
good = (root / path).read_text(encoding="utf-8")
files = [
    {"id": "good", "path": path, "content": good, "expect": "accepted"},
    {"id": "compile-error", "path": path, "content": good + "\nexample : (1 : ℕ) = 2 := by rfl\n", "expect": "rejected"},
    {"id": "sorry", "path": path, "content": good + "\ntheorem oma_smoke_sorry : (1 : ℕ) = 2 := by sorry\n", "expect": "rejected"},
    {"id": "axiom", "path": path, "content": good + "\naxiom oma_smoke_cheat : (1 : ℕ) = 2\n", "expect": "rejected"},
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
while time.time() - t0 < 50 * 60 and len(seen) < len(files):
    try:
        ev = lf.request("GET", f"/v1/batches/{bid}/events?after={after}&wait=30", timeout=45)
    except Exception as e:
        raw.append({"error": f"{type(e).__name__}: {e}"[:300]}); time.sleep(10); continue
    raw.append(ev)
    for e in ev.get("events", []) if isinstance(ev, dict) else []:
        after = max(after, int(e.get("seq", after) or after))
        r = e.get("result") or e
        if r.get("id") in {f["id"] for f in files} and r.get("verdict"):
            seen[r["id"]] = {"verdict": r.get("verdict"), "reason": str(r.get("reason"))[:300], "axioms": r.get("axioms"), "elapsed_ms": r.get("elapsed_ms")}
    if isinstance(ev, dict) and (ev.get("done") or any(e.get("type") == "batch.done" for e in ev.get("events", []))):
        break
out["raw_events"] = raw[:40]
out["verdicts"] = {f["id"]: {"expect": f["expect"], **seen.get(f["id"], {"verdict": None})} for f in files}
out["all_as_expected"] = all(v["verdict"] == v["expect"] for v in out["verdicts"].values())
out["wall_s"] = round(time.time() - t0, 1)
out["result"] = "ran"
print(json.dumps(out, indent=1, ensure_ascii=False))
