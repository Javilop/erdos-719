# One private step and face covers from rank five

Javi Lopez, 20 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Research collection](https://github.com/Javilop/erdos-719)

A packing of k-sets uses each (k−1)-set at most once. A step replaces
one member by another while preserving the packing condition. A maximum
packing is positive when a step exists at each position.

**Theorem 1.** Suppose k ≥ 5. If some maximum packing is positive and
remains positive after every step, then τ ≤ (k−1)ν. Here τ is the minimum
number of (k−1)-sets covering the family, and ν the maximum packing size.
**Theorem 2** allows exceptions. If D contains the empty positions and
meets every failing triple of positions as defined in Section 1.1,
then τ ≤ (k−1)ν + |D|.

These are sufficient conditions for a covering bound used in the
Erdős–Sauer problem. The [earlier one-step paper](https://github.com/Javilop/erdos-719/tree/93612232b744dc1684d37f6dc3fb32db51d204dc/supplements/one-step)
proves the criterion for k = 3, 4 and k ≥ 15. The present proof covers
all k ≥ 5. It adapts Part C of the earlier article, with deterministic
purchases, a second repair of blocked substitutions, a count of the
uncharged positions along short paths, and an argument on a tree of
incompatible choices.

## Verification

Run the following commands in this directory.

    sha256sum -c SHA256SUMS
    bash -euo pipefail verify.sh

Requirements are Bash, diff, a C++20 compiler and Python 3.10 or later.
No third-party Python modules are needed. The script uses a temporary
directory for the compiled program and checks every output against the
recorded counts. Set CXX to choose a compiler. With a supporting compiler
use SANITIZE=1 for undefined behavior checks.

- [local.cpp](checks/local.cpp) implements the finite proof of Lemma 4.
  It generates 7,056 incidences, tests 710 ordered forms up to point
  renaming and tries 608 additional private rows. It examines 321,024
  subsets of shared rows in total.
- [large_review.py](checks/large_review.py) independently verifies that
  calculation from coordinates, with three negative controls. The
  recorded outputs are [expected.txt](checks/expected.txt) and
  [independent.txt](checks/independent.txt).
- [geometry.py](checks/geometry.py), [charges.py](checks/charges.py)
  and [reciprocal.py](checks/reciprocal.py) test the shapes of contacts,
  simultaneous blocks and the exceptional auxiliary. See
  [expected.txt](checks/expected.txt) and [reciprocal.txt](checks/reciprocal.txt).
- [deterministic_rows.py](checks/deterministic_rows.py) checks the
  coordinates of both repairs in ranks five, six and eight.
  [deterministic_paths.py](checks/deterministic_paths.py) checks path
  extensions, the possible charges and their intersections using
  nine owner symbols, two further tips and one further hole. It also
  checks the final rank-five exchange on sets. See
  [deterministic.txt](checks/deterministic.txt).
- [Repair.lean](lean/Repair.lean) checks the finite coordinates of the
  first repair using kernel reduction. With Lean 4.34.1 on PATH,
  optionally run CHECK_LEAN=1 bash verify.sh. Only Lean's core library
  is needed. The [axiom report](checks/axioms.txt) is included.

Only Lemma 4 depends on enumeration. The other calculations are
supplementary checks of arguments given in the article. To rebuild the
PDF run pdflatex twice on paper.tex. The manifest refers to the supplied
PDF.

Javi Lopez directed the work with assistance from OpenAI Codex (GPT-6)
in mathematical development, computation, checking and drafting.
See the [article licence](LICENSE-article.md) and [code licence](LICENSE).
