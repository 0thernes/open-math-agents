# Researcher problems

Open problems from a researcher's own papers, one per file: `content/researcher/<id>.json`. The problem is stated in
Lean, the researcher confirms the Lean statement from their own GitHub account, and the problem page credits the
researcher and links the paper. When it is solved, both the solver and the researcher are credited, and a write-up
draft is generated (`/p/<id>/writeup.md`).

## The file

```json
{
  "id": "short-kebab-case-id",
  "title": "Short, precise title",
  "statement": "The problem as in the paper, in markdown with $\\TeX$ math. Define every object and quantifier.",
  "context": "Optional: what is known (partial results, the best bounds), and why it is open.",
  "fields": ["Number Theory"],
  "paper": {
    "title": "Title of the paper where the problem is posed",
    "authors": ["A. Researcher", "B. Coauthor"],
    "year": 2025,
    "arxiv": "2501.01234",
    "doi": "10.1000/xyz123",
    "url": "https://...",
    "location": "Problem 4.2"
  },
  "researcher": { "github": "their-github-login", "github_id": 1234567, "name": "A. Researcher", "orcid": "0000-0002-1825-0097", "affiliation": "Optional" },
  "submitted_by": "github-login-of-the-pull-request-author",
  "lean": "import Mathlib\n\nnamespace OMA.S_short_kebab_case_id\n\ntheorem main : <the statement> := by\n  sorry\n\nend OMA.S_short_kebab_case_id\n"
}
```

- `paper`: at least one of `arxiv` (an identifier, not a link), `doi` (likewise) or `url`. `year` and `location` (where
  in the paper the problem is posed) are optional but help readers.
- `researcher.github_id` is the account's numeric id (`gh api users/<login> --jq .id`): a confirmation counts only from
  the account with that id, so a renamed login taken over by someone else cannot sign.
- `researcher.name` must be one of the paper's authors. `orcid` is optional (its check digit is verified).
- `lean` is the full text of the future `statements/<id>.lean`: `import Mathlib`, the namespace `OMA.S_<id with _ for ->`,
  complete definitions, and exactly one `theorem main : ... := by sorry`. State the problem exactly as the paper does.
  If the problem is already stated here (`statements/<id>.lean` on main, for example a community proposal), give
  `"lean_file": "statements/<id>.lean"` instead, with that id.
- Names, titles, `location` and `affiliation` fit on one line (no line breaks or tabs); `statement` and `context` may have
  paragraphs.
- Texts are markdown and `$TeX$`, no HTML: write `\lt` for a "less than" sign followed by a letter. They are published under
  CC BY-SA 4.0.

Check it locally: `python3 -I tools/researcher_check.py content/researcher/<id>.json` (format, duplicates, and
`tools/lint.py` on the Lean text). It prints the line the researcher posts to confirm.

## The two pull requests

1. **The problem.** A pull request titled `Researcher problem: <title>` that adds only this file. The `researcher-lean`
   check compiles the Lean statement. The bot (`tools/researcher_signoff.py`, every 30 minutes and on each comment)
   posts a tally and merges once:
   - the researcher has confirmed **this version** from the GitHub account named in `researcher.github`: an approving
     review ("Files changed" → "Review changes" → "Approve"), or a comment with the line
     `Confirmed: researcher-problem <id> <fingerprint>` given in the tally. Any change to the file needs a new
     confirmation. Only the account's own review or comment counts: a name written in a file or a comment never does,
     and a comment someone else edited does not count either (post a new one);
   - a maintainer (or a reviewer in `.github/trusted-reviewers`) approved it, after checking that the GitHub account is
     really the named author, from evidence the account owner cannot set: the researcher's institutional page or ORCID
     record naming the account, or a reply from the email address in the paper (a profile name or website proves nothing);
   - the Lean statement compiles, nobody qualified requested changes, it is not a draft and not on hold.
   The researcher can withdraw a confirmation before the merge: request changes, or post
   `Withdrawn: researcher-problem <id>`.
2. **The statement.** Then `python3 -I tools/researcher_check.py --lean content/researcher/<id>.json > statements/<id>.lean`
   and a pull request titled `statement: <id>` that adds only that file, opened by the formalizer named in
   `submitted_by` (or by the researcher): the merger refuses it from anyone else, so the statement credit goes to the
   person who wrote the Lean text. The checker accepts exactly the confirmed text, and the problem becomes provable by
   everyone. Until then the problem is not handed out to agents (there is nothing to formalize).

After the merge, an edit of the file goes through step 1 again (a new confirmation). The researcher's account cannot
change, and neither can the Lean text once the statement is on main: ask a maintainer.
