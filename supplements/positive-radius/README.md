# Positive and unique private replacements in packings of four-sets

Javi Lopez · 20 December 2026

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Finite checks](checks/verify.cpp) · [Lean proof of Theorem 1 and Corollaries 3–4](../private-steps/formal-four/) · [Lean proof of Theorem 2, equality and decomposition](formal-unique/) · [Local sharp bound](formal-six/) · [Erdős 719 collection](https://github.com/Javilop/erdos-719)

A packing consists of four-sets sharing no triples with one another. Let ν be its maximum size and τ the minimum number of triples covering the four-sets. A private replacement of a packed row is a four-set outside the packing touching just that row in a triple.

- **Theorem 1** gives τ ≤ 3ν when some maximum packing and every maximum packing obtained from it by changing at most two rows have private replacements at every position. An explicit ten-row example meets this condition and has an empty position at distance three.
- **Theorem 2** gives the sharp bound 3τ ≤ 5ν when every row of every maximum packing has exactly one private replacement. Equality is attained by a fourteen-row family and also by the twelve tetrahedra of a triple system with 26 triples. Both examples have seven points.
- **Corollaries 3 and 4** describe nearby maximum packings with empty positions in any counterexample and give an additive bound from the exceptional subsets of a specified maximum packing.
- **The quantitative variant in Section 6** subtracts one unit per double book, two per longer book and one for certain other rich rows after suitable exceptional positions have been set aside. It also recovers up to two units at each single position depending on its internal rows and outstanding requests.

The paper includes the resulting sufficient condition for the triple-system case of [Erdős problem 719](https://www.erdosproblems.com/719). Under the hypothesis of Theorem 2 the number of pieces is at most T₃(n) − 4ν/3. The sharpness claim concerns the cover ratio. Section 9 also distinguishes these hypotheses from specific previous sufficient conditions on a connected family of unbounded packing number.

## Running the checks

From this directory run

~~~sh
bash verify.sh
~~~

The script also works when called by path from another working directory. It requires Bash, Python 3, a C++20 compiler and sha256sum. The default compiler is g++. Set CXX to override it. The script compiles into temporary storage, verifies the manifest, runs the checks and compares the output to [the archived record](checks/expected.txt). No network or proof assistant is required.

To rebuild the PDF and compare its extracted text as well, run

~~~sh
bash verify.sh --rebuild
~~~

This additionally uses pdfLaTeX with the packages listed in the source, plus pdftotext from Poppler. For a text comparison use the same TeX and Poppler versions as the archived build.

## What the proof checks

All calculations use exact row sets represented by integer masks. The C++ programs supply finite parts of the written proofs. The two general bounds now also have Lean proofs with their own checked certificates.

- [rows.hpp](checks/rows.hpp) tests local families by counting all extensions of packings one short of maximum size. Every possible additional row has at least two owners.
- [tables.hpp](checks/tables.hpp) tests two ordered private positions and every configuration of a center with two neighbors. It calculates every inclusion-minimal list of forced additional rows. The last three lines of the table are admitted only by the radius two test.
- [choices.hpp](checks/choices.hpp) forms option lists by intersecting the actual four-sets. It finds 15 minimal obstructions with pairwise compatible singleton choices. The possible lost private rows give 22 systems of complete lists. A local triple test excludes 20 of them.
- [demands.hpp](checks/demands.hpp) and [local_force.hpp](checks/local_force.hpp) identify the two remaining cases and check that all their special requests can be paid at isolated single positions without competing for directions.
- [cross.hpp](checks/cross.hpp) tests all identifications of two three-position groups when their requests are the same four-set. At every admissible identification there is an augmentation.
- [restore.hpp](checks/restore.hpp) treats up to two further owners in the presence of a chosen three-position group. It allows arbitrary fresh names for their added points and private options. It tests a further fresh point before concluding that the last lists can be completed on the finite support. Its final retests apply the same procedure with known rows used for special requests.
- [blocks.hpp](checks/blocks.hpp) checks the finite component assignments, the classification of their potential joint requests and the exact local cost in the equality example.
- [controls.hpp](checks/controls.hpp) checks the three-position obstruction involving a long book and a single position. It includes the ten-row example and tests on incomplete families, missing purchases and invalid private or duplicate rows. Earlier checks also require examples whose exchange would fail without the forced rows.

- [examples.py](checks/examples.py) checks the twelve-row equality example and the comparison construction with t = 4, including that both are the full families of tetrahedra of their shadows. The latter test uses all 960 choices outside the guards up to independent interchanges of the two fresh guard points. It includes a satisfiable control on a four-cycle and two negative controls for the shadow test.

## Separate Lean check of sharpness

The file [Sharp.lean](lean/Sharp.lean) uses Lean 4.34.1 and the Standard Library. It encodes both equality examples by bit vectors. In each case it proves a three-row packing, excludes four rows and proves that every packed triple has exactly one private replacement at each position. For the twelve-row example it also proves that the shadow has 26 triples and its full tetrahedron family is exactly the given family. It also proves a five-face cover and a lower bound of five for arbitrary lists of payments by proving completeness of a bounded covering recursion. See the [axiom report](lean/Sharp.txt).

~~~sh
lean -j1 lean/Sharp.lean
~~~

## Lean proofs of the general bounds

The [rank-four extension](../private-steps/formal-four/) proves Theorem 1 and Corollaries 3–4. The [unique-replacement extension](formal-unique/) proves Theorem 2, including both equality examples, arbitrarily many disjoint copies and the triple-system applications of both theorems. Its [proof guide](formal-unique/GUIDE.md) covers the local case splits, simultaneous choices and averaging over one common order. The [expanded statements](formal-unique/UniqueAudit.lean) give the exact hypotheses.

Both extensions use Lean 4.36.0 and the same pinned mathlib revision. They have separate workflows for [positive radius two](../../.github/workflows/four.yml) and [universal uniqueness](../../.github/workflows/unique.yml). The original Standard Library example proofs above remain available. The formalized results are conditional on the specified replacement properties.

## A local strengthening of Theorem 2

The [radius-six supplement](formal-six/) proves the sharp cover bound under a weaker condition. Fix a maximum packing. Among equally large packings obtained by changing at most six rows, require unique replacements everywhere and no increase in the number of touching pairs of private replacements. The [proof](formal-six/GUIDE.md) also gives a family of all tetrahedra on twice the packing size in vertices that separates the two hypotheses. See the [expanded statements](formal-six/RadiusAudit.lean) and [separate workflow](../../.github/workflows/six.yml).

## Attribution and licensing

Javi Lopez directed the investigation with extensive assistance from OpenAI Codex (GPT-6) for the mathematical arguments, computations, tests and drafting. The paper credits [Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/EXCHANGES.md) and earlier work on [two private replacements](https://github.com/Javilop/erdos-719-two-replacements), [single private replacements](https://github.com/Javilop/erdos-719-single-replacements) and [packing products](https://github.com/Javilop/erdos-719-packing-products). The mathematical arguments needed here are included in the paper and its checks.

The original software is under [MIT](LICENSE). The article, explanatory notes and original data are under [CC BY 4.0](LICENSE-DATA).
