# The Erdős–Sauer bound from rank 16,383

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Checks](checks/) · [Verification script](verify.sh) · [File digests](SHA256SUMS)

## Result

Let F be any finite family of distinct k-sets. Write ν for the maximum number of rows in F with no common (k−1)-face between any two, and τ for the minimum number of (k−1)-faces that meet every row by inclusion. For every k ≥ 16,384 the article proves

**τ ≤ (k − 1.004)ν.**

For an r-uniform hypergraph H with h edges on n vertices let m be the maximum number of edge-disjoint complete r-graphs on r+1 vertices in H. Write Tᵣ(n) for the corresponding extremal number. Applying the theorem to the family of all complete (r+1)-vertex sets in H gives

**h − rm ≤ Tᵣ(n) − 0.004m for every n and every r ≥ 16,383.**

This is a partial result on [Erdős Problem 719](https://www.erdosproblems.com/719). It strengthens [Paired exchanges for the Erdős–Sauer problem](https://github.com/Javilop/erdos-719-paired-exchanges/blob/8bccbc341d5b0012c2649edd87640b1c4fff1fa3/paper.pdf), which gave k − 1.002 for k ≥ 32,768. Both results are written proofs. The present article gives the proof independently of the earlier numerical certificate.

The argument bounds the number of conflicting pairs of exchanges and the triangles of conflicts with disjoint owners. Its graph inequality charges other triangles through a designated set of edges. Three different cost bounds apply to successive ranges of the weight still at risk.

**20 December 2026.** Section 12 now distinguishes the total candidate mass at one owner, at most 2kp/Y, from its contribution after multiplying by s, at most 2skp/Y. The red-edge bound 14skp/Y, the certificates and the theorem are unchanged. This clarification follows a comment by the Erdős Problem a Day reviewers on the [original PDF](https://github.com/Javilop/erdos-719/blob/1d8622bdf05648b45ec4fdc3a14cf222511188e3/supplements/marked-pairs/paper.pdf).

## Verification

Run this command in the article directory with Bash, GNU coreutils, diff and Python 3.10 or later. The checks use the Python standard library and need no network access.

```sh
bash -euo pipefail verify.sh
```

The script verifies the digests and compares freshly computed output with each supplied record. All acceptance tests use integers or exact rational arithmetic.

- [Small marking rules](checks/marks.py) verify the orbit counts, the cap and the changes of reference in Sections 5 and 6. The [counts](checks/marks.out) include two negative controls.
- [Local checks](checks/local.py) test the graph inequality through order five with every designation of red edges. The [record](checks/local.out) gives the failures when one charge is omitted, plus checks of the distance and incidence counts. The general arguments are in Sections 4, 10 and 14.
- [Primary certificate](checks/budget.py) implements the stated binomial truncations, sampling bounds, prices for 4,864 intervals and final truncation. The [upper sum](checks/budget.out) is below 0.246319 per packed row.
- [Independent arithmetic](checks/independent.py) uses full binomial powers, binary root bounds, direct evaluation of the counting expressions and a different integration bound. The [second record](checks/independent.out) gives a separate check of the target. Negative tests include halving each proposed price and doubling the external load limit in Section 18. They concern these sufficient inequalities.
- [Table check](checks/tables.py) compares both tables in the source with the inputs and results. Its [record](checks/tables.out) covers individual changes to all 31 entries.

## Partial formal checks

[Counting.lean](checks/Counting.lean) checks the deletion algebra for Lemma 4, the deduction of (18) from its expected-count hypotheses, and the final budget implication. The counting hypotheses are explicit. The [axiom report](checks/lean.txt) records the dependencies. The main script does not invoke Lean.

For a separate check, set `ARTICLE` to the absolute path to this directory. From a Mathlib checkout at [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) with its dependencies built and Lean 4.34.1, run

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 "$ARTICLE/checks/Counting.lean"
```

## Article and attribution

Run `pdflatex paper.tex` twice on a copy in a separate directory with TeX Live, Latin Modern and the packages listed in the source. Sections 3, 5, 7, 8 and 10–14 adapt arguments by Javi Lopez from [The Erdős–Sauer decomposition bound from rank 262143](https://github.com/Javilop/erdos-719-rank-threshold/blob/19b3dfb1ff53a7f78403f27b4c2edf8604507c76/paper.pdf) and [Paired exchanges](https://github.com/Javilop/erdos-719-paired-exchanges). The small tests, incidence bounds and numerical choices have been revised. The article gives the mathematical sources and scope of each contribution.

Javi Lopez directed this work and used OpenAI Codex (GPT-6) extensively for mathematical research, proof development, literature review, code, verification and writing. The original code is [MIT licensed](LICENSE). The article, source, README and original data are available under [CC BY 4.0](LICENSE-DATA).
