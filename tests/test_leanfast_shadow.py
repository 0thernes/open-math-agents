#!/usr/bin/env python3
"""tests/leanfast_shadow.py: a negative is labelled by its head commit's check-proof verdict, never an older commit's;
a head never checked is "unchecked_head"; a rejection for a reason other than Lean's is told apart (non_lean)."""
import ast, pathlib, re
# The script runs at import (git, GitHub, leanfast): take only its constants and labelling functions.
tree = ast.parse((pathlib.Path(__file__).resolve().parent / "leanfast_shadow.py").read_text(encoding="utf-8"))
want = {"CHECK", "NON_LEAN", "head_verdict", "non_lean"}
keep = [n for n in tree.body if (isinstance(n, ast.FunctionDef) and n.name in want)
        or (isinstance(n, ast.Assign) and {getattr(t, "id", None) for t in n.targets} & want)]
assert len(keep) == len(want), [getattr(n, "name", None) for n in keep]
ns = {"re": re}
exec(compile(ast.Module(body=keep, type_ignores=[]), "leanfast_shadow.py", "exec"), ns)
head_verdict, non_lean, CHECK = ns["head_verdict"], ns["non_lean"], ns["CHECK"]

SHA, OLD = "36184571db72b8cc17a8c68a37f4b249f6e280a8", "0ccacc4569cc3734152eabf14508e493a9b0fd2e"
U = "https://github.com/lefttosolve2/open-math-agents/actions/runs/"
def run(i, conclusion, path=CHECK): return {"id": i, "path": path, "status": "completed", "conclusion": conclusion}
def bot(body): return {"user": {"login": "lefttosolve-merger[bot]", "type": "Bot"}, "body": body}
def rej(reason, rid, tail=""): return bot(f"**REJECTED**: {reason}. Push a fixed file to this pull request, or move on. "
                                         f"[Run]({U}{rid}{tail})")

# An older commit was rejected, the head passed (#174872, #30161): accepted, whatever the old comment says.
old = rej("does not compile", 100)
assert head_verdict(1, SHA, [run(200, "success")], [old])[:2] == ("accepted", "check-proof passed at head")
# The head's own run failed and the comment citing it says why: a Lean rejection is kept as the reason.
v = head_verdict(1, SHA, [run(200, "failure")], [rej("compiler reported errors", 200)])
assert v == ("rejected", "compiler reported errors", 200) and non_lean(v[1]) is None
# A run id that only starts like the head's is another run: no reason (the script then asks which steps ran).
assert head_verdict(1, SHA, [run(200, "failure")], [rej("already proved: x", 2001)]) == ("rejected", None, 200)
# Already proved at head (#176902, #173308): rejected, but not for Lean, so the script skips it.
v = head_verdict(1, SHA, [run(200, "failure")], [old, rej("already proved: proofs/a.lean is on main. A new proof "
                                                         "replaces it only if it is at least 5% shorter", 200)])
assert v[0] == "rejected" and v[1].startswith("already proved: proofs/a.lean is on main. A new") and non_lean(v[1])
# The head's only run is a startup_failure (no check-proof run) and the comment cites an older run (#149912, #152431).
assert head_verdict(1, SHA, [run(300, "startup_failure", "BuildFailed")], [old]) == (
    "unchecked_head", "head commit: startup_failure", None)
assert head_verdict(1, SHA, [run(300, "cancelled")], [old])[0] == "unchecked_head"
assert head_verdict(1, SHA, [], [old]) == ("unchecked_head", "head commit: no run", None)   # #364
# A fault at head is not a rejection.
fault = bot(f"**FAULT** (our side, not your proof): x. [Run]({U}200)")
assert head_verdict(1, SHA, [run(200, "failure")], [fault])[0] == "unchecked_head"
# The newest completed check-proof run decides; a later cancelled one does not hide it.
runs = [run(201, "cancelled"), run(200, "failure"), run(150, "success")]
assert head_verdict(1, SHA, runs, [])[:2] == ("rejected", None)
# A batch check cites the head itself (#pr-<n>-<sha12>); another head's anchor does not count, nor a person's comment.
b = rej("does not compile", 9, f"#pr-57-{SHA[:12]}")
assert head_verdict(57, SHA, [], [b]) == ("rejected", "does not compile", None)
assert head_verdict(57, OLD, [], [b])[0] == "unchecked_head"
person = dict(b, user={"login": "someone", "type": "User"})
assert head_verdict(57, SHA, [], [person])[0] == "unchecked_head"
print("head verdict ok")

for r in ("already proved: proofs/a.lean is on main", "already on main: proofs/a.lean (someone else's was merged first)",
          "uses forbidden axioms: sorryAx", "axiom audit failed", "lint: forbidden construct",
          "a shorter proof was merged first", "a pull request must add exactly one file under proofs/",
          "no comment for the head run; rejected before compiling", "this proof was filed before its statement was merged"):
    assert non_lean(r), r
for r in ("does not compile", "compiler reported errors", "timeout: over 30 minutes",
          "no comment for the head run; the compile step ran"):
    assert non_lean(r) is None, r
print("non-lean ok")
