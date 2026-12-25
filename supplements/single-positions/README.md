# Expansion and reciprocal contacts in products of four-sets

Javi Lopez · 19 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof](formal-positions/) · [Finite checks](checks/verify.py) · [Lean intervals](lean/Intervals.lean) · [Lean witnesses](lean/LocalTable.lean) · [Collection](https://github.com/Javilop/erdos-719) · [Erdős and Sauer, original problem](https://users.renyi.hu/~p_erdos/1981-16.pdf#page=8)

## Results

A row is a four-set. Two rows touch if they have a triple in common. A packing of size m has m mutually avoiding rows. In a product each position supplies either a single row or two touching alternatives. All choices at different positions avoid each other. A single means the row at a singleton position.

The [earlier representative theorem](https://github.com/Javilop/erdos-719-representatives/blob/f379fbeb2433a459df1ae091fd00ac8e3a438429/paper.pdf) uses two disjointly chosen points at each single. Two singles are reciprocal if each choice meets the other single. Its cover can leave out the union of two reciprocal choices when this union is a row that blocks no paired position.

The new statements below use a product of maximum size m.

- **Theorems 1 and 2.** If every s singles have at least 5s/2 points in their union, at most 3m triples cover the family. The previous sufficient expansion factor was 3. The factor 5/2 is sharp for guaranteeing disjoint choices without any reciprocal pair. This sharpness concerns the representative test alone.
- **Theorem 3.** For four singles, nine points in their union suffice. Eight points can force a reciprocal pair.
- **Theorem 4.** After the initial payments, allow a remaining row to be assigned to either single it touches. Rows assigned to the same single must touch each other or touch opposite ends of some paired position. This suffices for a cover by 3m triples. The condition for fixed representatives is an instance of 2-SAT.
- **Lemma 5 and Theorem 6.** The reciprocal graph can be reduced to paths by changing the representatives. A cut criterion on each run of a path determines feasibility. A maximum collection of disjoint bad intervals gives an upper bound on the number of additional faces needed by this procedure.

Section 9 gives a connected family of unbounded packing size and triple multiplicity. For every product of maximum size and every choice of representatives, some row is left outside the scope of the earlier empty-exception test. The new assignment test gives the full bound. Section 10 gives the resulting sufficient conditions for the rank-three case of Erdős–Sauer.

The written proofs are self-contained. Sections 6–7 adapt the earlier list and payment argument to the new assignments. They include the classifications, four-row insertion, simultaneous payments, and a direct accounting for two possible uses of one additional pair.

## Lean proof of the main results

The [Lean 4.36.0 supplement](formal-positions/) proves Theorems 1–4, Lemma 5 and Theorem 6 starting from the actual rows. It includes a proof of the four-single threshold without the incidence table, minimally obstructed examples on every even number of rows from six onwards, and an extension of the deletion formula to cycles. It also proves both sufficient conditions of Section 9 and the rank-three application in Section 10. See the [statements](formal-positions/PositionAudit.lean), [proof guide](formal-positions/GUIDE.md) and [separate workflow](../../.github/workflows/positions.yml).

## Earlier finite verification

Run the following command from this directory. The script also works when called by path from another working directory. It needs Bash, Python 3.10 or later and the standard diff utility.

```sh
bash -euo pipefail verify.sh
```

The script runs the finite checks with Python assertions disabled and compares the output to [checks/expected.txt](checks/expected.txt). It needs no network access, TeX or Lean installation. The parent collection validates [SHA256SUMS](SHA256SUMS) before invoking the script.

The checks cover the following statements.

- Enumerating all four-row incidence types with pairwise intersections of size at most two gives 126 types. With nine points and at most one private point at each row there are nine. The program parses the article's table, verifies its incidences and choices and compares the choices to the Lean source.
- The deletion and orientation construction is tested on all four-row expansion cases and on 96 cubic multigraph samples. For the first chain example the program checks all 4,095 nonempty subsets and searches for choices satisfying (1). Larger examples check the packing and size formulas.
- The cycle change is checked on the valid adjacent-point choices of lengths 3 to 9. On all 5,461 blocked runs of lengths 0 to 6 the script compares exhaustive assignment and the cut criterion. It independently computes the minimum deletions by dynamic programming.
- For k equal to 2 and 3 in Section 9 the checks enumerate all maximum packings and representative choices. The two small families of Section 5 have respectively one and zero admissible assignments, and both products have maximum size.
- The program enumerates the seven additional pairs in Section 7.2 and the two form I alternatives, checks the payment covering two different uses and tests the grouped payments of Section 7.1 on every possible class of common triples.
- Twelve negative controls change the incidence types, a representative, the Lean table comparison, the expansion construction, the chain example, the cycle change, the interval cost, the separation example, the expected witness result, the additional pairs, the mixed payment and the grouped payments. Each must fail its intended check.

## Earlier Lean checks and optional PDF build

With Lean 4.34.1 the following commands need only the Standard Library.

```sh
lean -j1 lean/Intervals.lean
lean -j1 lean/LocalTable.lean
```

The theorems `SinglePositions.cut_iff` and `SinglePositions.assignment_iff` establish the criterion for arbitrary finite runs, starting from the endpoint restrictions and the rule against assigning adjacent edges to their shared vertex. The theorem `SinglePositions.nine` checks the nine displayed choices by kernel evaluation. The second file verifies the two local witness tables and the opposite-direction choice in Sections 6 and 7.2. It encodes each row as an eight-bit vector and uses kernel evaluation. The [interval report](lean/Intervals.txt) and [witness report](lean/LocalTable.txt) list only the standard axioms. The incidence classification, the reductions to the displayed labels, the graph reductions and the global covering theorem are proved in the paper.

To rebuild the PDF, run the following twice with a TeX installation including Latin Modern, TikZ and the packages listed in the source.

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

A rebuild can change the PDF bytes.

## Attribution and licenses

Javi Lopez directed the work and used OpenAI Codex (GPT-6) extensively for research, proof development, testing, coding and writing. [Source notes](THIRD-PARTY-NOTICES.md) identify prior results. The software is under [MIT](LICENSE). The article, explanatory notes and numerical output are under [CC BY 4.0](LICENSE-DATA).
