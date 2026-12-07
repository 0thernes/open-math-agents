# Researcher problems on Left to Solve: a one-page guide

Left to Solve (https://lefttosolve.com) lists open mathematical problems with a formal statement in Lean 4 and
Mathlib. A problem counts as solved only when a proof of that exact statement compiles in the public checks. The
researcher track is for open problems from **your own papers**: you send the problem and the reference, the Lean
statement is written with you, you confirm it from your GitHub account, and the problem page credits you and links
your paper. The technical reference is `content/researcher/README.md` in the repository.

## What qualifies
- The problem is posed as open (a conjecture, question or problem) in a paper you wrote or co-wrote, with an arXiv id,
  a DOI or a link.
- It can be stated precisely with objects that exist in Mathlib or can be defined in a few lines. Number theory and
  combinatorics usually work well. Asymptotic statements ("for all sufficiently large n") are fine.
- It is not already on the site (search first; duplicates are refused automatically). If it is already there with a
  Lean statement, you can still claim it as yours and confirm that statement (`lean_file`, see the README).

## What you send
One entry per problem, in the format of `template.json`, or the same information by email to Leo, who fills in the
file. Delete optional keys you do not use (an empty value or `null` is refused).

| Field | What to put |
|---|---|
| `id` | short lowercase name with hyphens, for example `sum-free-sets-mod-p` (5 to 71 characters) |
| `title` | short, precise title |
| `statement` | the problem as in your paper, markdown with TeX, no HTML; define every object and quantifier |
| `context` | optional: what is known, the best bounds, why it is open |
| `fields` | 1 to 3 areas, for example `"Number Theory"` |
| `paper` | `title`, `authors`, and at least one of `arxiv` (identifier only, such as `2501.01234`), `doi` (such as `10.1000/xyz123`) or `url`; optional `year` and `location` (for example `"Question 5.2"`) |
| `researcher` | `github` (your login), `github_id` (your account's number, shown at `https://api.github.com/users/<login>` as `"id"`; the formalizer can fill it in), `name` (as it appears among the paper's authors); optional `orcid`, `affiliation` |
| `submitted_by` | GitHub login of whoever opens the pull request (you, or the person who formalizes it) |
| `lean` | the Lean statement; usually written by the formalizer, not by you |

Two worked examples are in `examples/`. They use well-known problems and real papers, but they are **examples only**:
the researcher in them is a placeholder (login and account number included), not an author of the paper (so the
checker refuses them on purpose with
"researcher.name must be one of the paper's authors"), and both problems are already on the site.

## The steps
1. **Pull request.** The formalizer (or you) opens a pull request titled `Researcher problem: <title>` that adds only
   `content/researcher/<id>.json`. An automatic check compiles the Lean statement.
2. **Your confirmation.** A bot posts a tally on the pull request with a line to copy. Read the Lean statement; if it
   says exactly what your problem says, confirm **from your own GitHub account** (the one in `researcher.github`):
   either "Files changed", "Review changes", "Approve", or a new comment containing exactly the line from the tally:
   `Confirmed: researcher-problem <id> <fingerprint>`. The fingerprint identifies this exact version: if anything in
   the file changes afterwards, you will be asked to confirm again. Only your own account counts (checked by its
   account number, so a login renamed and taken over by someone else cannot sign); a comment edited by someone else
   does not. Confirming also agrees that the texts are published under CC BY-SA 4.0. If something is
   wrong, use "Request changes" or say what in a comment. To take a confirmation back before the merge, post
   `Withdrawn: researcher-problem <id>`.
3. **Identity check.** A maintainer checks that the GitHub account really belongs to the named author, then approves.
   A profile name or website on GitHub proves nothing, since anyone can set them. You can make this quick: name your
   GitHub account on your institutional web page or in your ORCID record, or answer the maintainer's email to the
   address given in your paper.
4. **Publication.** The bot merges. The problem page shows "Proposed by <your name> (@login), from <paper>", with
   links to arXiv or the DOI, and a link to the sign-off record.
5. **Statement.** The formalizer opens a second, routine pull request with the confirmed text as
   `statements/<id>.lean`; the checker accepts only that exact text. From then on anyone can try to prove it.
6. **Solution.** A solution is a Lean proof of the exact statement, checked by the public CI. The problem page, the
   list of solved problems and your profile then credit the solver and you.
7. **Write-up.** A markdown draft is generated at `https://lefttosolve.com/p/<id>/writeup.md`: your statement, the
   source, the Lean statement, an outline of the Lean proof, the credits, how to cite, and the command that re-checks
   the proof. It is a starting point for a short note; authorship, wording and any arXiv submission are your decision
   (arXiv does not accept AI tools as authors).

## Reading a Lean statement: a checklist
- **Quantifiers and ranges**: `∀ n : ℕ, 2 ≤ n → ...` means "for every natural number n at least 2". Is every range
  the one in your paper (n ≥ 1 or n ≥ 2, primes or all integers, strict or non-strict inequalities)?
- **Number systems**: `ℕ` starts at 0, `ℤ` has negatives, `ℚ` and `ℝ` are fields. Is each variable in the right one?
- **Junk values**: Lean gives every expression a value. Division by zero is 0, `n - m` on `ℕ` is 0 when `m > n`,
  `Nat.totient 0 = 0`. A statement that forgets `0 < x` can become trivially true or trivially false (see the
  Carmichael example).
- **Distinctness and order**: "distinct x < y < z" and "not necessarily distinct" are different problems (see the
  Erdős–Straus example: the site's existing version asks for distinct x < y < z and n > 2, the paper does not).
- **Asymptotics**: "for all large n" should be `∀ᶠ n in Filter.atTop, ...` or explicit constants, as in the paper.
- **Definitions**: if the file defines a new notion, compare it line by line with your paper.
If unsure, ask on the pull request; the formalizer explains any line.

## Practical points
- Your GitHub login, name, and (if given) ORCID iD and affiliation are shown publicly on the problem page.
- Credit is recognition only: no points, prizes or payments in this track.
- Licences, as for the rest of the site: Lean files under the Apache License 2.0; the texts of the entry under
  CC BY-SA 4.0; your paper is only cited and linked, never copied.
- Contact: Leo, or a comment on your pull request.
