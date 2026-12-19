# Packing excess over a block system

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Problem 719](https://erdosproblemaday.com/problem/719) · [Collection](https://github.com/Javilop/erdos-719)

## Result

Let F be any finite family of k-sets, k ≥ 4. Rows touch in a common (k−1)-set. Write ν for the maximum size of a packing of mutually avoiding rows and τ for the minimum number of (k−1)-sets covering the rows. A block comprises all the k-subsets of a (k+1)-set. Fix b blocks in F whose supports intersect pairwise in at most k−2 points.

If ν ≤ b+4, then τ ≤ (k−1)ν. For nonempty F, equality holds precisely in rank four when F is itself a block system. The prescribed blocks can be a proper subset of it. There is no upper bound on b or the number of points.

The largest possible packing outside the prescribed blocks has size eight in rank four, six in rank five, five in ranks six through nine and four in higher ranks. In rank four such a packing uses at most sixteen points. At size eight it has five possible forms up to point relabelling.

The rank-four proof uses the [classification through packing number 23](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/paper.pdf) as a prior theorem. Section 14 gives a consequence for a smallest tight family outside the block systems with the covering inequality on every subfamily. The packing excess here differs from the [clique covering gap](https://github.com/Javilop/erdos-719-clique-gap/blob/72cb7cf00a78b7f89879d1e5be9eb4014b78b440/paper.pdf).

For the Erdős–Sauer application, F is the full family of simplices of a (k−1)-uniform hypergraph H. The result gives the decomposition bound in the stated class. Section 15 spells out this step.

## Reproduction

Run the following command in this directory with Bash, GNU coreutils, diff, g++ with C++17 support, and Python 3.11 or later. No third-party Python packages or external downloads are needed.

```sh
bash -euo pipefail verify.sh
```

The [script](verify.sh) verifies [file digests](SHA256SUMS), compiles both programs, reconstructs the lists in a temporary directory, runs the checks and compares all outputs with the supplied records. The rank-four enumeration and exclusion are part of the proof.

- [enumerate.cpp](checks/enumerate.cpp) generates packings up to relabelling from the empty packing, tries compatible supports and checks all subpackings as in Sections 3 and 4. It obtains the bound of sixteen points during the computation. [Class counts](checks/enumerate.out) give the distribution by union size.
- [prune.cpp](checks/prune.cpp) tests possible largest exterior packings simultaneously in rounds as in Sections 5 to 7. Both programs use [sets.hpp](checks/sets.hpp). The [rounds](checks/prune.out) end with empty lists. Omitting the second support test at size five leaves [913 classes](checks/relaxed.out).
- [examples.py](checks/examples.py) checks [six examples](checks/examples.out) directly against the rows of the given blocks, including the five nonisomorphic eight-row packings. [tables.py](checks/tables.py) compares both numerical tables with the generated lists and runs [77 mutation tests](checks/tables.out).
- The argument for higher ranks is written. [higher.py](checks/higher.py) gives [supplementary checks](checks/higher.out) of covers by four edges, all 660 labelled linear triple systems on seven rows in which every five rows contain a line, incidence restrictions, examples and arithmetic.

## Optional Lean checks

In the checks directory, with Lean 4.34.1 and its standard library, run

```sh
lean -j1 -s65536 Incidence.lean
```

[Incidence.lean](checks/Incidence.lean) checks both incidence obstructions in Sections 11 and 12 under explicit geometric constraints. The theorem `noFour` uses seven bits for the rows. In `disjoint` all masks record membership on the five points of the central row. The three masks 30, 29 and 27 omit three different points. The `bv_decide` proofs use native checking. [Printed dependencies](checks/lean.txt) identify the assumptions. Two further theorems check arithmetic in Sections 7 and 14. These are partial formalizations. The main verification script does not use Lean.

## Article and licensing

To rebuild the article, run `pdflatex paper.tex` twice on a copy in a separate directory using TeX Live with Latin Modern and the packages listed in the source.

Javi Lopez directed this work and used OpenAI Codex (GPT-6) extensively for mathematical research, proof development, coding, verification and writing. The original code is [MIT licensed](LICENSE). The article, source, README and original data are available under [CC BY 4.0](LICENSE-DATA).
