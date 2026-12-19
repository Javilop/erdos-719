# Lifting local exchanges through books of four-sets

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Project index](https://github.com/Javilop/erdos-719) · [Supplement](https://github.com/Javilop/erdos-719/tree/main/supplements/book-lifts)

## Results

A book in a packing of four-sets consists of a packed row and private replacements through a common triple. Its width counts the replacements. The paper studies what remains when one pays for the bases of selected books and removes all members containing a purchased base.

* **Theorem 1** gives a covering bound after any prescribed number of rounds. It allows private replacements to be recomputed at each round. Starting from the last round, the widths are 13, 43, 133 and, in general, 15 times a power of three minus two. The proof uses no enumeration. If b rows have been removed, p remaining rows have fewer than two private replacements and ℓ remaining rows have at least three through one face, the bound is τ ≤ 3ν + p − 2(b + ℓ).
* **Theorem 2** gives a local property after a single round of deletions. Width four suffices for the remaining packing to be maximal and the private replacements at any one row to touch pairwise. The pairwise claim uses a finite check. An example shows that width three can fail for this claim.

The results apply to arbitrary finite families of four-sets and give sufficient conditions for the desired decomposition in [Erdős Problem 719](https://erdosproblemaday.com/problem/719).

## Relation to earlier work

The proof of Theorem 1 uses the choice and payment arguments of [Two private replacements in every rank, Sections 2–8](https://github.com/Javilop/erdos-719-two-replacements/blob/bd968a4027e6eaf0fdfc36650d9ea9bd08bc06fa/paper.pdf). The zero-round bound was known there. Appendices A and B include the complete four-set proofs of the choice lemma and payment rules. In the choice lemma there are at most four edges to orient, which shortens the proof. The new argument lifts local improvements through successive deletions. After those deletions one need not assume a maximum packing.

[Two simultaneous insertions around a packing row, Sections 2 and 6](https://github.com/Javilop/erdos-719-double-insertions/blob/89e4542b140fca96346bfa374503385f85418517/paper.pdf) allows a mix of ordinary and auxiliary lists and imposes a condition on connected components. Our two-centre selection concerns the case in which every additional owner is a book with at least four private replacements. There is no restriction on the number of books in a component. [Conflicts of private replacements and twenty-three four-sets, Sections 5–6](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/paper.pdf) treats a single target with other selected replacements at the same time. The hypotheses and conclusions of these earlier tests differ from those of this paper.

## Reproduction

Use Bash, Python 3.10 or later, a C++20 compiler called `c++`, and the standard Unix tools. No third-party Python packages are needed. From the supplement directory run

```sh
sha256sum -c SHA256SUMS
bash -euo pipefail verify.sh
```

The script compiles [geometry.cpp](checks/geometry.cpp) and runs the separate Python check in [robust.py](checks/robust.py) and [flex.py](checks/flex.py). Both implementations find 664 row lists and 121,818 choices of bases. Of the latter, 410 require the additional selection step. The script compares the two tables, rejects two changed versions of the test, runs [examples.py](checks/examples.py) and [profiles.py](checks/profiles.py), and compares the complete output with [counts.txt](counts.txt). A temporary build directory is removed on exit.

The profile test checks the initial improvements in Sections 2.1–2.2. It generates outside names in order of first use after fixing the names added by the owners. Among 9,950 profiles it counts 288 occurrences of the exceptional pair bound at eleven points. The examples include two rounds of removals, the width-three obstruction and sensitivity of the strict inequality in the exceptional case.

The optional command `lean checks/Counts.lean` checks eight arithmetic steps in Lean 4.34.1 without Mathlib. The recorded axioms appear in [lean.txt](lean.txt). This check covers only the named numerical implications. The covering arguments and the justification of the finite enumeration are in the article. The continuous integration script does not use Lean or LaTeX.

To rebuild the article in a separate directory, run `latexmk -pdf -outdir=../book-lifts-build paper.tex` with Latin Modern and standard LaTeX packages installed.

## Attribution and licensing

Javi Lopez used OpenAI Codex (GPT-6) extensively in the mathematical research, proof development, testing, programming and drafting. Original code is under the [MIT license](LICENSE). The article, explanatory text and original data are under [CC BY 4.0](LICENSE-DATA). Cited works retain their own attribution and terms.
