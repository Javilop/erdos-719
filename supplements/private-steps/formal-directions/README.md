# Private rows, payments and simultaneous exchange

[Article](../paper.pdf) · [Lean source](PrivateDirections.lean) · [Original two-step check](../lean/TwoSteps.lean)

This supplement proves a covering criterion for actual finite sets in every rank k ≥ 3. It also proves the full inequality τ ≤ (k−1)ν when k ≥ 5 and a maximum packing has private representatives with pairwise distinct added points. The general theorems in the article use further arguments for choosing representatives and distributing payments.

## What the proof checks

Use a finite family F of k-sets, a packing M of **maximum size**, and an exceptional set D contained in M. Rows touch if they share a face of size k−1. For each U in M outside D choose a private row P(U) in F outside M. It must touch U and avoid every other packed row. Multiple choices are allowed.

Join U and V when they share k−2 points and their selected private rows touch. Let X be the points of U outside V. Use X ∩ P(V) as the direction at U if that intersection is nonempty, and X ∩ P(U) otherwise. Each direction has at most one element. Choose up to k−3 points at each vertex so that each edge has at least one endpoint whose chosen set contains its direction. Reusing the same point costs nothing extra.

The public declarations in the namespace PrivateCover include the following.

| Declaration | Conclusion |
|---|---|
| dirCard, common, forced | Size of a direction, intersection of two owners and the forced deletion when both options avoid a request |
| augment | Simultaneously replacing all owners and inserting a missed target gives a packing with exactly one extra member |
| cover | The preceding direction condition gives a cover by at most (k−1)\|M\| + \|D\| actual faces |
| byOrientation | Assigning each edge to one endpoint, with at most k−3 assignments per vertex, suffices |
| inevitable | At any target, a choice of private rows at all its owners avoiding the target must contain a contact between two of those rows |
| pooledCover | Once preliminary purchases and the row-dependent assignment rule below are supplied, every row is covered |
| typeA | For k ≥ 5 the unequal-tip contacts admit a bounded assignment when their neighbours have distinct tips locally |
| distinctTips | For k ≥ 5 pairwise distinct added points give the numerical bound without any direction or reachability assumption |

The construction buys all faces of each exceptional row. Elsewhere choose two points J in U ∩ P(U) outside the assigned labels. Buy every deletion from U except the two in J, and also buy the face obtained by removing J from U ∪ P(U). For any missed row, its owners' private choices avoid it. A collision of two of those choices would pay the missed row by a forced deletion. The simultaneous exchange therefore increases the packing size.

For distinctTips, each selected row adds one point, its tip. If P(U) and P(V) touch, the tip at V belongs to P(U), since otherwise P(U) would touch V. Unequal tips leave only k−1 possible labels at U. Each edge uses two incidences, and 2(k−3) ≥ k−1. Hall's theorem on the edges, with k−3 slots at each end, gives an assignment. The proof uses the actual finite sets and constructs the cover.

## Interface with the article

Sections 2 and 5 give the individual purchases and the request geometry. To apply pooledCover, supply a preliminary payment B and a total payment A containing B. At every target still missed by B, choose one private row avoiding the target at every owner. Choices may vary by target. If a collision occurs, the rule requires an ordered colliding pair with its first direction paid in A. The proof derives the existence of a collision and then coverage. The sizes of A and B in this formulation, simultaneous choices at rich owners, and pooled assignments in low ranks require the separate arguments of the article.

The individual budget in cover is sufficient, but two-step positivity alone need not imply it. In a rank-three block from Section 12, append the point 0 to each of 23, 56, 24, 45, 25 and 36. Of the six maximum packings only 23, 56 stays positive through two steps. The private rows 24, 45 touch, and the directions 2 and 5 do not fit the zero individual budget. Sections 10 and 12 allow the pooled payment 02, 05 and 03. The second test below checks both endpoint choices.

[The short local argument](two-step.md) supplies the local distinctness condition at singles for the unequal-tip part of Section 5. The [new local supplement](../formal-local/) formalizes this argument. The general treatment of same-tip collisions is still outside the formal proof. Neither the finite enumeration nor the two full covering theorems of the article are claimed to be formalized here.

## Reproduction

Use Lean 4.36.0, the pinned Mathlib version and Python 3.10 or later. Run inside this directory.

    export LEAN_NUM_THREADS=1
    lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Finset.Union Mathlib.Data.Finset.Prod Mathlib.Combinatorics.Hall.Finite
    lake build
    bash ci/check.sh

The script runs the following independent Python examples.

* controls.py checks 15 explicit covers including four instances of Section 12, 300 direction tests and 15 negative controls.
* separation.py exhausts the maximum packings in the six-row block and checks the pooled payments.
* two_step.py verifies the local extension lists and the counterexample obtained by removing the second step.

The formal check inspects all 13 public theorem axiom reports, reruns the original source, requires seven altered statements to fail at their proofs, and performs a fresh kernel replay. A rejected alteration shows that the given proof fails for that alteration. It does not by itself refute the modified assertion.

The code in this directory is distributed under [Apache 2.0](LICENSE-APACHE). The build uses [Lean](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4). The article’s authorship and assistance statement applies to this supplement.
