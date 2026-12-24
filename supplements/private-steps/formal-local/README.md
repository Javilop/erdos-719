# Local private changes and covers of finite set families

[Article](https://github.com/Javilop/erdos-719/blob/716752ce288a902d22583312aa641e45c80b4f02/supplements/private-steps/paper.pdf) · [Earlier formal supplement](https://github.com/Javilop/erdos-719/tree/716752ce288a902d22583312aa641e45c80b4f02/supplements/private-steps/formal-directions) · [Independent signatures](Audit.lean)

This supplement proves the [local distinctness argument](https://github.com/Javilop/erdos-719/blob/716752ce288a902d22583312aa641e45c80b4f02/supplements/private-steps/formal-directions/two-step.md) of Section 5 in Lean. It then proves covering bounds in ranks at least five and in rank three under the additional conditions below. Each final proof produces a set of actual faces and proves that every row contains one of them.

## Scope

Let F be a finite family of k-element sets. Two rows touch when they share at least k−1 points. A packing M has mutually avoiding rows. We assume M is a packing of maximum cardinality in F. A private row at u is an element of F outside M touching u and avoiding every other member of M. A position is single if it has exactly one private row.

Choose an exceptional set D contained in M and one private row P(u) at each position outside D. The **tip** at u is the unique point in P(u) outside u. A contact between distinct positions u,v is **relevant** if P(u),P(v) touch and u,v share exactly k−2 points. This intersection size is necessary when u,v both own the same row. The rank-three and higher-rank statements use the same convention.

The bound with exceptions is

    τ(F) ≤ (k−1)|M| + |D|.

Here τ(F) is the smallest number of faces of size k−1 covering F. Taking D empty gives τ(F) ≤ (k−1)ν(F), where ν(F) is the packing number.

| Lean declaration | Conditions beyond the choices above |
| --- | --- |
| [tripleCover](TripleCover.lean) | k = 3. Every relevant contact outside D has unequal tips. The selected rows can be nonunique. No step tests are required. |
| [singleLocalCover](StarCover.lean) | k ≥ 5. All positions outside D are single. Relevant contacts there have unequal tips. Test the triples of positions whose selected private rows form a two-edge star. |
| [peeledLocal](PeelCover.lean) | k ≥ 5. First delete any positions whose remaining directions fit their budgets. Apply the single-position, unequal-tip and local star conditions only to the positions left. |
| [fullyPeeled](PeelCover.lean) | k ≥ 3. If all positions outside D can be deleted by the preceding rule, the private choices alone suffice. |

The versions `tripleGlobal`, `singleGlobalCover` and `peeledGlobal` take D empty. In the last two, positivity of the original packing and of every packing reached by one or two private changes implies all the required local tests. A second step uses the private rows of the **new** packing.

In a local test on u,v,w, keep only the rows of F avoiding every original representative outside this triple. Test positivity through two steps from the three representatives in that restricted family. A local test includes all three positions in each reached packing. The proof of `tested_remaining` restores the frozen representatives after every change, and `maximum_remaining` proves that the restricted packing is maximum.

The hypotheses above cover parts of the two theorems in the article. The unrestricted selection for rich positions, the exchanges for unresolved equal-tip contacts, and the general rank-three assignment still require additional arguments. The full rank-four case is outside this supplement.

## Two short tests of the rank-three hypotheses

Write 012 for the set of points 0, 1 and 2. Compare the rank-three criterion with the two-step condition on the **chosen packing** when D is empty.

* Take the five triples 012, 013, 034, 045 and 025. Their contacts form a five-cycle. Every maximum packing consists of two nonadjacent triples and both positions are single. Every step preserves maximum size, so all reachable packings are positive. For 012 and 034 the private rows are 025 and 045. They touch and both add 5. By symmetry this equal-tip obstruction applies to every maximum packing. The direction at each endpoint is nonempty, so the zero budget also precludes a first deletion. The three pairs 01, 03 and 05 cover the family.
* Take 012, 013, 134 and 234 with the maximum packing 012, 234. The private rows 013 and 134 touch with different tips 3 and 1. The hypotheses of `tripleGlobal` hold. Yet after replacing 012 by 013 the position 234 has no private row.

The [tests](smoke.py) enumerate both examples. The first is a case still outside the formalized rank-three criterion. The second shows that the new purchase rule also has applications beyond two-step tests on a given packing.

## How the proofs fit together

1. [StarGeometry](StarGeometry.lean) derives the coordinates of two contacts from the actual sets. If two neighbours have the same tip f different from the central tip e, four named points of the central row and three outside points control the configuration.
2. [StarCounts](StarCounts.lean) compares each intersection with the intersection at the original centre. Seven integer indicators record membership in an arbitrary candidate row. Cardinality inequalities account for every other point. The proof does not depend on enumerating a fixed ground set.
3. [StarSwaps](StarSwaps.lean) proves `equalTipForbidden`. Replacing v by its private row forces a choice x at u. Starting again, replace u by its private row and v by x. This forces a choice y at w. The sequence replacing u and then w by y leaves no option at the changed centre. The contradiction needs the centre and one neighbour to be single. The other neighbour need only supply its selected private row.
4. [StarRestriction](StarRestriction.lean) transfers this conclusion to any such triple in a larger maximum packing. [StarCover](StarCover.lean) uses it to discharge the local distinctness hypothesis of the earlier Hall assignment. Distinct tips on the entire packing are unnecessary.
5. [TripleEdges](TripleEdges.lean) shows that in rank three each relevant neighbour contains the two points exchanged by the central private change. Two relevant neighbours would share a pair, so the relevant edges form a matching. [TriplePayments](TriplePayments.lean) chooses one endpoint of each edge to pay for its direction. The other endpoint's exchange pair covers the internal row at risk. [TripleCover](TripleCover.lean) combines these purchases with all faces of each exception.
6. [PeelCover](PeelCover.lean) computes directions using the earlier definition `dir`. A position may be removed when its relevant contacts within the current set use at most k−3 distinct directions there. It pays all of them. Reversing the sequence extends any assignment on the final set to an assignment on the entire original set outside D. This permits rich positions and equal-tip contacts at the deleted positions. The local tests always use the original family with the other representatives frozen.

## Reproduction

Use elan, Lean 4.36.0, Mathlib v4.36.0 and Python 3.10 or later. Run inside this directory.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Card Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Union
lake build
lake env python3 -B verify.py
python3 -B smoke.py
lake env leanchecker -v --fresh PeelCover
```

The proof sources build in dependency order. The last line replays the final module with all transitive imports. The checking client is separate from the proof chain. The local irreducibility hint on `remaining` in the client keeps the comparison of frozen families from expanding the underlying filter.

* `verify.py` checks the digest of the upstream proof, all 44 public theorem axiom reports, 14 positive signatures and 40 deliberately altered signatures. Only propext, Classical.choice and Quot.sound are allowed. The altered signatures must fail with type mismatches at their proof terms. This tests that the supplied proofs detect changed statements.
* `smoke.py` exhausts the 1,024 families of triples on five points, including all 4,021 maximum packings across those families, and checks 19,681 purchase plans. It also checks a six-point equal-tip exclusion, two rank-five components with a repeated tip, the one-step counterexample from the earlier supplement with an added common point, and a rank-five equal-tip star with a rich leaf. The Python scripts use only the standard library and require assertions enabled.

## Provenance

[PrivateDirections.lean](PrivateDirections.lean) is byte-for-byte identical to the earlier supplement at commit `716752ce288a902d22583312aa641e45c80b4f02`. It accounts for 13 of the public theorems. The new modules contain 31 further public theorems. They use `import all PrivateDirections` to access the definitions and some internal lemmas of that pinned source. The article's authorship and assistance statement applies to this supplement. The code is distributed under [Apache 2.0](LICENSE-APACHE).
