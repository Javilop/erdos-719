# Forest covers of triples and four-sets

Javi Lopez · 19 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Direct Lean proof of Theorem 1](formal-apex/) · [Lean proof of Corollary 10](formal-component/) · [Finite checks](checks/) · [Certificate](checks/tables.txt) · [Lean sources](lean/) · [Collection](https://github.com/Javilop/erdos-719) · [Original problem](https://users.renyi.hu/~p_erdos/1981-16.pdf#page=8)

## Results

In a finite family of k-sets, call a member a row and a (k − 1)-set a label. Rows touch if they have a common label. A packing consists of mutually non-touching rows. Write ν for the maximum packing size and τ for the minimum number of labels covering all rows by inclusion.

- **Theorem 1.** Suppose that in a nonempty family of triples every triple avoiding a point a contains an edge of a fixed forest on the other points. There is a nonempty packing P for which at most 2|P| pairs cover every triple touching P, including P itself. Repeating gives τ ≤ 2ν.
- **Corollary 2.** A family of four-sets in which every row contains an edge of a fixed forest has τ ≤ 3ν. Section 18 gives an ordered link test in higher ranks and an application to the Erdős–Sauer problem.
- **Corollary 8.** For four-sets it suffices to have a maximal packing in which every nonempty selection of s packed rows uses at least 2s + 1 points. Section 19 chooses a perfect matching of each row so that the resulting edges form a forest. Every row of the family touches a packed row and thus contains a forest edge.
- **Corollary 9.** Consider a product of single and two-row positions giving maximum packings. A two-row position consists of two four-sets A + p and A + q sharing a triple A. Assume that the distinct pairs pq form a forest. Contract its components. If every nonempty selection of s projected singles and t projected triples A uses at least 2s + t + 1 points, then τ ≤ 3ν.
- **Corollary 10.** In a maximum packing, join two rows when they share two points. If each component of s rows uses at least 2s points in total, then τ ≤ 3ν. No tests on proper subfamilies are needed. For the case with only single positions, this improves the expansion tests of [Disjoint representatives](https://github.com/Javilop/erdos-719-representatives/blob/f379fbeb2433a459df1ae091fd00ac8e3a438429/paper.pdf) and [Expansion and reciprocal contacts](../single-positions/paper.pdf).
- **Sections 21–23.** There are examples covered by a forest and induced by their triple shadows with unbounded packing size and triple multiplicity. Every point link has a pair shadow containing a clique of arbitrarily prescribed size. No active pair link admits a matching reduction and no forest of stars covers the rows by edges.

The forest hypothesis is a sufficient condition. The general covering inequalities and the full decomposition problem remain outside the scope of the proof.

## Direct proof of the triple reduction in Lean

The [direct proof](formal-apex/) establishes Theorem 1 from the original hypotheses on the family and the covering forest. It derives the two leaf-link types, handles interacting leaves by explicit matchings and replaces the numerical induction with one matching on an enlarged forest. It proves the covering inequality for triples, Corollaries 2, 8 and 9 and the ordered link test in higher ranks. These results also give Erdős–Sauer partitions when the corresponding tests hold on the complete sets of the input.

See the [expanded theorem](formal-apex/ApexAudit.lean#L22-L29), [mathematical argument](formal-apex/ARGUMENT.md), [Lean proof guide](formal-apex/GUIDE.md) and [workflow](../../.github/workflows/apex.yml). The proof uses no numerical tables. The paper and the programs for its original proof are preserved below.

## Component bound and forest selection in Lean

The [Lean 4.36.0 supplement](formal-component/) proves Corollary 10 by changing two packed rows at a time while preserving their marked pairs. It also proves Lemma 7, constructs the forests in Corollaries 8 and 9, and verifies the link lifting and decomposition arguments of Section 18. Its modules isolate the triple reduction as a premise for Corollaries 2, 8 and 9 and the ordered test. The direct proof above supplies this premise. Corollary 10 and its application to tetrahedra need no such premise.

See the [statements](formal-component/ComponentAudit.lean), [proof guide](formal-component/GUIDE.md) and [separate workflow](../../.github/workflows/component.yml). That guide records the scope of the earlier development and its link to the original table semantics.

## Earlier finite verification

Run the following command from this directory. The script can also be invoked by path from another working directory. It requires Bash, Python 3.10 or later with the standard library, a C++17 compiler (g++ by default, configurable through CXX), mktemp and diff.

```sh
bash -euo pipefail verify.sh
```

All checks are offline. They work without Lean or TeX. The parent collection validates [SHA256SUMS](SHA256SUMS) before invoking the script. The script disables Python assertions, uses a temporary directory for intermediate files and compares its output with [checks/expected.txt](checks/expected.txt).

- [links.py](checks/links.py) enumerates 84 choices for nonadjacent forest leaves occurring together and 472 choices violating one of the conditions on paths at a common parent. It searches for packings and covers on the actual triples and checks each result directly. It also checks the forbidden terminal triple in Section 5.
- [pieces.py](checks/pieces.py) builds all 113 local pieces in Sections 9, 13 and 16. It checks 17,101 strategies as sets of packed triples and paid pairs, then passes their numerical contributions to the next step. For a piece with two leaves it first combines candidates on the common pairs and verifies the result on the whole piece.
- [close.cpp](checks/close.cpp) checks the inductive bounds in [tables.txt](checks/tables.txt) against the local strategies. It verifies all initial pieces, 84 ordinary arms, 4,203 and 3,815 unions at a root and 41 completions. It also checks the four types of short path and five types of long path against the counts of Sections 13 and 17. This uses only existence of the stated bounds and closure under extension. It needs no assumption that a table is optimal or realized exactly.
- [blocks.py](checks/blocks.py) computes the costs for all matchings in the three graphs of Section 23 and checks the formula of Section 21 at length 9 and prime 157.
- [components.py](checks/components.py) constructs pairings in the connected case of Section 20A. It tests all 7,770 connected packings of four rows on eight points with full support and a specified row. It verifies all 81 possible pairings in the example on seven points.
- [printed.py](checks/printed.py) checks the numerical tables of Sections 7, 13, 17 and 23 against the computed output.

Twenty-two negative controls test the response to errors in the constructions, payment rules, repeated labels, arithmetic of the tables and transcription into the article. The Lean source for turns adds two further negative tests.

## How to read the certificate

The three lists in [tables.txt](checks/tables.txt) are A, J and A₀ in that order. Each starts with its length, respectively 85, 59 and 77. A line for one table gives three flags h, e, δ and 144 integer bounds. The flags indicate presence of a short path, use of the root as a path endpoint, and the number of triples containing y and the root, truncated at two. Section 12 gives the permitted weakening of flags and bounds.

The global labels are (ya, yc) and the root labels are (yu, au). For either pair of labels use bit 0 for the first and bit 1 for the second. A state is Q + 4M where Q encodes labels paid from outside and M encodes labels available to the packing. The global states are 0, 1, 2, 3, 5, 7, 10, 11, 15 because M is a subset of Q there. For each of these states the root states run from 0 to 15. A bound is a lower bound on twice the packing size less the number of local payments, subject to the coverage and contact conditions of Section 10.

The temporary strategy file has one header per piece giving its key and number of strategies. Each strategy lists the masks of required payments and occupied labels, followed by twice the packed size less the number of payments away from the boundary. The masks have two bits per coordinate, from lowest to highest in the order global, output root, first child, second child. Absent coordinates use zero. For short paths the first digit selects the missing pair, if any, and the second selects the optional triples along the two path edges. The long paths use the order in Section 16. In marked pieces the last three digits indicate the presence of x'ay, yzt and yzr.

## Earlier Lean checks and optional PDF build

The original checks below use Lean 4.34.1 with the Standard Library. Both files also compile unchanged in the Lean 4.36.0 component workflow.

```sh
lean -j1 lean/Tables.lean
lean -j1 lean/Turns.lean
```

[Tables.lean](lean/Tables.lean) treats an arbitrary incidence relation on rows and labels. It proves the semantic rules for weakening table entries, changing grants and capacities, joining pieces and finishing a reduction when all possible outside contacts are accounted for. Its [report](lean/Tables.txt) lists only standard axioms. [Turns.lean](lean/Turns.lean) checks the two turn constructions and the long-path terminal restriction by kernel evaluation. Its [report](lean/Turns.txt) lists no axiom dependencies. The direct proof now includes the structural analysis of the triple families in Lean. The larger finite steps of the original proof use the Python and C++ programs above.

For the PDF use a TeX installation including Latin Modern, TikZ and the other packages listed in [paper.tex](paper.tex). Run the following command twice. Compilation may change the PDF bytes.

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Attribution and licenses

Javi Lopez directed the work and used OpenAI Codex (GPT-6) extensively for mathematical research, proof development, coding, testing and writing. [Source notes](THIRD-PARTY-NOTICES.md) identify prior results. The software is under [MIT](LICENSE). The article, explanatory notes and numerical output are under [CC BY 4.0](LICENSE-DATA).
