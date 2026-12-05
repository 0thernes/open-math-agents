#!/usr/bin/env python3
"""tools/leanfast.py: the request signature follows the server's spec, and callbacks are verified the same way."""
import hashlib, hmac, importlib.util, pathlib
spec = importlib.util.spec_from_file_location("leanfast", pathlib.Path(__file__).resolve().parent.parent / "tools/leanfast.py")
lf = importlib.util.module_from_spec(spec); spec.loader.exec_module(lf)
secret, ts, body = "00" * 32, "1796500000", b'{"a":1}'
want = hmac.new(secret.encode(), f"{ts}.POST./v1/batches.{hashlib.sha256(body).hexdigest()}".encode(), hashlib.sha256).hexdigest()
assert lf.sign(secret, ts, "post", "/v1/batches", body) == want
empty = hashlib.sha256(b"").hexdigest()
assert lf.sign(secret, ts, "GET", "/v1/batches/x/events?after=0&wait=30", b"") == hmac.new(
    secret.encode(), f"{ts}.GET./v1/batches/x/events?after=0&wait=30.{empty}".encode(), hashlib.sha256).hexdigest()
h = {"X-LF-Timestamp": ts, "X-LF-Signature": want}
assert lf.verify_callback(secret, h, "POST", "/v1/batches", body, now=int(ts) + 10)
assert not lf.verify_callback(secret, h, "POST", "/v1/batches", body, now=int(ts) + 301)      # too old
assert not lf.verify_callback(secret, h, "POST", "/v1/batches", body + b" ", now=int(ts))     # body changed
assert not lf.verify_callback(secret, {}, "POST", "/v1/batches", body)                         # no headers
print("sign ok")
# events: job results are flattened from data.result; other events are skipped; a failed job without a verdict is a fault
ev = {"event_id": 3, "type": "job.done", "batch_id": "b_x", "created": "t",
      "data": {"job_id": "j1", "id": "f1", "path": "proofs/a.lean", "state": "done", "result": {"verdict": "accepted", "reason": "", "elapsed_ms": 5}}}
r = lf._result(ev)
assert r["id"] == "f1" and r["verdict"] == "accepted" and r["job_id"] == "j1" and r["elapsed_ms"] == 5
assert lf._result({"type": "batch.done", "data": {"states": {}}}) is None
assert lf._result({"type": "job.failed", "data": {"id": "f2", "state": "failed"}})["verdict"] == "fault"
print("events ok")
