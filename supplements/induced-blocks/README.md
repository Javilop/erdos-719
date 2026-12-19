# Removing complete five-point blocks in tetrahedron packings

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Erdős Problem 719](https://erdosproblemaday.com/problem/719) · [Collection](https://github.com/Javilop/erdos-719)

## Result

Let F consist of all tetrahedra of a finite three-uniform hypergraph. Write ν for the maximum number of tetrahedra with no repeated triple and τ for the minimum number of triples covering F.

Take any collection of complete five-point blocks whose supports meet pairwise in at most two points. Let N be a packing meeting each support in at most two points per row. Assume the size of N plus the number of blocks equals ν. Delete all the rows in the blocks. A remaining row outside N is private to U in N when U is the only row of N it touches in a triple.

**Theorem 1** gives τ ≤ 3ν if every row of N has at least two private rows, with no bound on multiplicity. For w rows with fewer than two, the article proves τ ≤ 3ν + w and gives explicit savings. The term 3ν gives the Erdős–Sauer decomposition bound whenever the savings cover w.

N may be smaller than a maximum packing of the remaining family. Section 8 gives examples with this property, arbitrarily large multiplicity, and linearly many weak rows in every maximum packing before removal. With no blocks the basic criterion follows from [Two private replacements in every rank](https://github.com/Javilop/erdos-719-two-replacements/tree/bd968a4027e6eaf0fdfc36650d9ea9bd08bc06fa). This article treats the stated class of tetrahedron families.

## Verification

Run the following command in this directory with Bash and Python 3.11 or later. No third-party Python packages are needed.

```sh
bash verify.sh
```

The script compares both runs with the archived text files. It does not require Lean or LaTeX.

- [Selection check](checks/verify.py) verifies Lemma 2 in Section 6. The 586,717 list systems include all assignments up to the relabellings described there. The first 1,354 systems requiring support restrictions reduce to 943 after adding the extra options. The two support rules leave 93 systems requiring a check of coexistence. The two complete branches are instances of the configuration in Section 7. The code checks the displayed packing and all 74 unions of triple contacts. It also reruns the final stage with each type of rule omitted. See [counts](checks/counts.txt).
- [Examples](checks/examples.py) uses ordinary sets. It checks the closure example, the small layered families, a reciprocal pair of exceptional doubles and a long donor. Removing a necessary donor face must leave the prescribed row uncovered. See [output](checks/examples.txt).

## Independent Lean checks

The following commands use Lean 4.34.1, the bundled SAT solver, and the Lean standard library. Run them in this directory.

```sh
lean -s65536 lean/Selection.lean
lean lean/Exceptional.lean
```

[Selection.lean](lean/Selection.lean) treats the lists and the possible supports symbolically, with no sorting by type and no Python input. Each list has a pair of options. A repeated entry codes a short list. In the label of an outside point, i represents the point added by owner i. Fresh labels start at 4. A support field below 4 represents absence. Five bits suffice for all labels needed in any one configuration.

The statements `select2`, `select3` and `select4` test all possible choices by disjunction. The five-bit masks record the support rows still available. They intersect by bitwise AND. The four-owner conclusion allows the explicit exception from Section 7. The `bv_decide` tactic checks SAT certificates using native evaluation. [Printed dependencies](lean/Selection.txt) disclose the native assumptions.

[Exceptional.lean](lean/Exceptional.lean) checks the six displayed rows against the local triple shadow, their pairwise avoidance, and the 74 unions by kernel reduction. [Printed dependencies](lean/Exceptional.txt) show no axioms for these two checks. The reduction of tetrahedron packings to the selection problem, the book payments, and the counting argument are written proofs. There is no claim of a full formalization of Theorem 1.

## Rebuilding the article

Run `pdflatex paper.tex` twice in a separate build directory containing a copy of the source. The PDF uses Palatino through the mathpazo package. The file [SHA256SUMS](SHA256SUMS) lists the supplied files apart from itself.

## Attribution and licensing

Javi Lopez used OpenAI Codex (GPT-6) extensively for the mathematical arguments, literature review, code, tests, and preparation and revision of the text. Original code is available under the [MIT license](LICENSE). Text and data are available under [CC BY 4.0](LICENSE-DATA).
