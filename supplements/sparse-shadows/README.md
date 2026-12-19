# A density bound for arbitrary families of triples

Javi Lopez · 19 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [First verifier](checks/verify.py) · [Second verifier](checks/medium.py) · [Lean sources](lean/) · [Collection](https://github.com/Javilop/erdos-719) · [Original problem](https://users.renyi.hu/~p_erdos/1981-16.pdf#page=8)

## Results

For a family of triples its shadow is the graph of all pairs occurring in those triples. Two triples touch if they share a pair. A packing consists of mutually non-touching triples. Write ν for its largest size and τ for the minimum number of pairs covering the family by inclusion.

- **Theorem 1.** If the family is nonempty and the average degree of its shadow on the active points is at most 141/20, some nonempty packing P has its entire neighbourhood covered by at most 2|P| pairs. The neighbourhood includes P. If every nonempty subgraph of the shadow has average degree at most 141/20, repeated reduction gives τ ≤ 2ν.
- **Corollary 10.** Order the points of a family of four-sets and group its rows by least point. Removing that point in each group gives the forward links. If all their shadows have maximum average degree at most 141/20, then τ ≤ 3ν for the four-sets, using triples as labels. For rows of size r + 1 the same test after deleting ordered prefixes of length r − 2 gives τ ≤ rν. For simplex families this proves the corresponding instances of the Erdős–Sauer inequality.
- **A necessary condition.** In a nonempty family of (r + 1)-sets without a reduction at cost r per packed row, write aᵢ for the number of i-sets contained in its rows. Section 19 gives 20r aᵣ > 141 aᵣ₋₁.
- **Examples.** Section 20 gives shadows with maximum average degree in the interval (7, 7.05], unbounded packing size and unbounded pair multiplicity. For four-sets the forward-link test can hold even when some full links exceed the density threshold and every active pair link fails the matching test in Section 2.

[Puleo](https://arxiv.org/abs/1308.2211) obtained the threshold below seven for all triangles of a graph. Here the triples can omit any triangles of the shadow, and the density threshold increases to 7.05 inclusive. For example, Proposition 5.1 in the graph proof packs triangles away from a centre which can be absent in an arbitrary family. The proof in this article allows two disjoint missing pairs in a five-point link. It uses simultaneous packings in several links, with finite steps at degrees seven and eight. There is no separate restriction on maximum degree or the number of triples containing a pair.

## Verification

Run the following command from this directory. The script can also be invoked by path from another working directory. It requires Bash, Python 3.10 or later with its standard library, and diff.

```sh
bash -euo pipefail verify.sh
```

The check is offline. It needs no Lean or TeX installation. The parent collection validates [SHA256SUMS](SHA256SUMS) before invoking the script. The script uses Python with assertions disabled and compares its output to [checks/expected.txt](checks/expected.txt).

- In Sections 6–7, [verify.py](checks/verify.py) enumerates 4,347 labelled profiles with ten choices of an edge in each. It checks all 43,320 direct constructions and the conditions for the matching argument on the 150 remaining choices. It compares all four frequency rows to the article.
- In Sections 8–9, the same program checks 5,812 certificates on sets of triples and pairs. Across the 16 low-link choices and all 32,768 graphs per choice, exactly 80 labelled cases are left unmarked. All obey Lemma 5. These are necessary conditions only.
- In Section 11, the program compares the displayed packings and covers with the Lean data and the Python table. It tests the constructions on 19 labellings, including all identifications of the two exterior triples in case D.
- In Sections 12–13, [medium.py](checks/medium.py) treats two points of degree seven. It tests each of the 32,768 graphs on either side for each possible number of common triples. It keeps active links without a matching reduction, takes representatives on the side with at least as many edges, then uses the common-degree and six-cycle rules. Over 928 orbits on that first side, 558,207 pairs remain. It verifies all 101 certificates, applies their relabellings, checks that every remaining pair is covered and compares all six frequency rows to the article.
- For Sections 14 and 16, it checks that a surviving link of order seven has a vertex of degree at least four and verifies 30 labellings of the nine-point construction.
- Fifteen negative controls test the membership, budget, packing, outside labels and coverage requirements. They include dropping the payment for pair 12 in case B, shortening a required matching at degree eight and changing a matching in the subcubic case.

### Certificate formats

Each line gives a key and the packed triples, then a slash and the paid pairs. A valid certificate applies to every choice containing all its packed triples and avoiding every optional triple that touches the packing without being covered. The verifiers derive those requirements and exclusions from the displayed data. They do not call the searches that found the certificates.

In [degree7.cert](checks/degree7.cert), digits 7 and 8 represent the centres x and y. A single-digit key gives the number k of common triples. Where present, the next letter indicates that the extra point is absent (n), inside O (i) or outside O (o). The final digit gives the number of disjoint missing pairs in D. An optional [search](checks/discover.py) for this first file can be run on a Unix system.

```sh
python3 -B -O checks/discover.py | cmp - checks/degree7.cert
```

In [medium.cert](checks/medium.cert), the two key digits are k and h in Section 13. The centres are 8 and 9. On both sides the k common triples use third points 0 through k − 1. The first h points are the common shadow neighbours. The other neighbours of 8 are numbered from 6, and those of 9 from h. The verifier restores the mandatory triples, checks the certificate on the whole allowed interval, then applies all permitted permutations to its two required and two excluded edge sets. A bit string with one bit per second-side graph tracks coverage. In the program the variable d denotes k from the paper.

The optional [search for this second file](checks/discover_medium.py) uses the verifier to identify remaining graph pairs and apply symmetries. It chooses the packing by enumerating a possible shared triple and edge-disjoint matchings. After trying payments at the first centre it covers the remaining requirements at the second centre by branching on an uncovered edge. To check byte-for-byte regeneration, run

```sh
python3 -B -O checks/discover_medium.py | cmp - checks/medium.cert
```

## Optional Lean and PDF builds

These formal checks use Lean 4.34.1 with the Standard Library.

```sh
lean -j1 lean/ThreeCentres.lean
lean -j1 lean/Corners.lean
lean -j1 lean/Charge.lean
```

[ThreeCentres.lean](lean/ThreeCentres.lean) checks the four constructions of Section 11. [Corners.lean](lean/Corners.lean) checks the two subcubic matchings, the six-cycle choice and the normalized packings and cover on nine points. Both use direct kernel evaluation. The [first](lean/ThreeCentres.txt) and [second](lean/Corners.txt) reports list no axiom dependencies.

In [Charge.lean](lean/Charge.lean), the theorem `SparseShadows.sumOfDegrees` proves the strict degree-sum bound for arbitrary lists satisfying the structural inequalities and equality of sent and received totals. Its [report](lean/Charge.txt) lists only standard axioms. The proofs of the structural inequalities and the lifting are in the article. The larger finite steps use the Python verifiers.

To rebuild the PDF, run the following command twice with a TeX installation including Latin Modern and the packages listed in [paper.tex](paper.tex). Compilation may change the PDF bytes.

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Attribution and licenses

Javi Lopez directed the work and used OpenAI Codex (GPT-6) extensively for mathematical research, proof development, coding, testing and writing. [Source notes](THIRD-PARTY-NOTICES.md) identify prior results. The software is under [MIT](LICENSE). The article, explanatory notes and numerical output are under [CC BY 4.0](LICENSE-DATA).
