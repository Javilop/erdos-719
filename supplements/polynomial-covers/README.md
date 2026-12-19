# Face covers with a polynomial size bound

Javi Lopez · 19 December 2026

[Article (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Verification script](verify.sh) · [Checks and certificates](checks/) · [Earlier article](https://github.com/Javilop/erdos-719-superpolynomial/blob/d81dfe4d16cff337be7c097f8c4868942f368b73/paper.pdf)

For a finite family $\mathcal F$ of distinct $k$-sets, let $m$ be its maximum packing size and $\tau$ its covering number with respect to faces of size $k-1$. The packing has no repeated face. A cover contains at least one face of each row. The family can be arbitrary.

**Theorem 1.** If $k\ge4$ and $92|\mathcal F|\le k^3m$, then $\tau\le(k-1.01)m$. The table in Section 10 gives larger sufficient upper bounds on $|\mathcal F|/m$ for nonempty families. Examples include $0.022k^3$ from $k=100$, $0.24k^3$ from $k=300$, $0.009k^4$ from $k=1000$, $0.55k^4$ from $k=4000$, $0.001k^5$ from $k=10000$ and $7k^5/4000$ from $k=16384$.

**Theorem 2.** For $k\ge2^{256}$ put $T=\lceil (\log_2 k)/16\rceil$. If $1/k\le h\le2^{-32}$ and $|\mathcal F|\le h^{-T}m$, then $\tau\le(1-0.99h)km$. In particular, if $d\ge2$, $k\ge\max(2^{256},2^{16d})$ and $|\mathcal F|\le k^d m$, take $h=2^{-16d}$. The saving is a positive fraction of $km$ for each fixed polynomial degree. The rank threshold in this second theorem is very large.

**Erdős Problem 719.** Apply these results with $k=r+1$ to the family of all simplices of a simple $r$-uniform hypergraph $G$. On $n$ vertices this family has at most $nm$ members by modular colouring. For $r\ge3$ and $n$ at most the size bound in Theorem 1, the packing and the remaining single edges give at most $T_r(n)-m/100$ parts, where $T_r(n)$ is the simplex Turán number. This is a partial result. The [unrestricted-order bound from rank 16,383](../marked-pairs/paper.pdf) has a different coefficient.

## Reproduction

From this directory run

```bash
bash -euo pipefail verify.sh
```

The script verifies the local SHA-256 manifest and reproduces all seven text certificates with Python 3.10 or later, Bash, GNU coreutils and diff. It uses no network access or third-party Python packages. The two rational computations use only the seven input integers per line in [ranges.txt](checks/ranges.txt). They give independent upper sums for the same mathematical integral.

| Files under checks | Scope |
| --- | --- |
| [prices.py](checks/prices.py) · [output](checks/prices.out) | Sections 4 and 9–11. The 43 intervals use 14,190 cells in total. Powers of integers enclose the roots. All costs round up. The analytic tail includes a negative control. |
| [independent.py](checks/independent.py) · [output](checks/independent.out) | Second rational computation with 20,640 cells, a series bound for the logarithm and dyadic rates. Tests altered rates, size bounds and the tail correction. |
| [tables.py](checks/tables.py) · [output](checks/tables.out) | Checks the printed table against the inputs and cost certificates. Rejects three table mutations. Evaluates the series and the error bound in Section 14. |
| [geometry.py](checks/geometry.py) · [output](checks/geometry.out) | Local changes, owner intersections, diagonal tests and conditional probabilities. Includes the 5,366,274 menus in ranks four and five and tests for failure of weakened rules. |
| [priority.py](checks/priority.py) · [output](checks/priority.out) | Counts pair repairs and compares the priority charges with direct inclusion-exclusion. Tests all 167 antichains of nonempty subsets of four variables at each of six parameter choices. Includes a counterexample to taking a trapezoid on a pointwise minimum. |
| [linear.py](checks/linear.py) · [output](checks/linear.out) | Independent bound for the loss in Theorem 2 using the integer part of the logarithm. Includes three sensitivity checks. |
| [triangles.py](checks/triangles.py) · [output](checks/triangles.out) | Contact and triangle counts, sampling probabilities and failures of two altered independence estimates. |

The primary calculation for Theorem 1 is part of the proof. The remaining checks test the written arguments. A failed numerical control for a stronger parameter choice is a failure of that certificate alone.

## Lean and typesetting

[PolynomialCovers.lean](checks/PolynomialCovers.lean) checks five algebraic implications in Lemmas 5–9 over the rationals, taking the counting and expectation bounds as inputs. The combinatorial arguments and integral estimates are given in the paper. These Lean checks are separate from the shell verification. In a Lean 4.34.1 Mathlib checkout at revision `d13f23b723b8a846827a245b89c10fc7d3f11612`, run `lake env lean -j1 /path/to/checks/PolynomialCovers.lean`. Each axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.

To typeset the article, run `pdflatex paper.tex` twice on a copy in a separate directory with TeX Live, Latin Modern and the packages in the source.

## Sources and licences

Sections 3–8 develop the private-row choices of Yu, Davis and collaborators and Lopez, and the sampling and priority methods of Nicolas Fernando Martini. Sections 12–14 adapt the triangle-free sample in [A logarithmic saving for integral face covers](https://github.com/Javilop/erdos-719-large-rank/blob/126dbd6f2eb681180f7837d8fc80ca2bd547385a/logarithm.pdf). The article specifies the mathematical sources and comparisons.

Javi Lopez directed this work and used OpenAI Codex (GPT-6) extensively for mathematical research, proof development, literature review, code, verification and writing. The original code is [MIT licensed](LICENSE). The article, source, README and original data are available under [CC BY 4.0](LICENSE-DATA).
