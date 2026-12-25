# Single positions in products of four-sets

[Statements](PositionAudit.lean) · [Proof guide](GUIDE.md) · [Article](../paper.pdf) · [Workflow](../../../.github/workflows/positions.yml)

This directory proves Theorems 1–4, Lemma 5 and Theorem 6 of Javi Lopez's [*Expansion and reciprocal contacts in products of four-sets*](https://github.com/Javilop/erdos-719/tree/2e577454d42a4a71a68e2b6ab1b24aa117c34656/supplements/single-positions) in Lean 4.36.0. It also proves the one-source and insertion criteria of Section 9 and the rank-three application on all tetrahedra of a finite triple system.

A **position** is one four-set or a choice between two distinct four-sets meeting in a triple. Four-sets from distinct positions share at most two points. If the number *m* of positions is the packing number ν, the expansion, four-single or assignment hypothesis gives a cover of the entire family by at most 3*m* triples. The expansion test applies only to the singles. The assignment test allows reciprocal pairs. For general *m* the proofs produce either such a cover or a packing of size *m* + 1.

Start with [PositionAudit](PositionAudit.lean). The namespace is `Representatives.Positions`. The earlier product definitions are in `Representatives.Full`.

| Result | Main declarations |
| --- | --- |
| Disjoint choices, exactly at the Hall threshold | [`disjoint_iff`](PositionCopies.lean) |
| Theorem 1 and a restriction to reduced subfamilies | [`expansion_marks`, `reduced_bound`, `expanded_bound`](PositionExpansion.lean) |
| Theorem 2 for every real constant below 5/2 | [`Sharp.sharp_expansion`](PositionSharpness.lean), [`Sharp.minimally_bad`](PositionChains.lean) |
| Theorem 3 and the eight-point obstruction | [`four_bound`](PositionFour.lean), [`sharp_four`](PositionEight.lean) |
| Theorem 4 on the actual rows, plus the 2-SAT test | [`compatibility_alternative`](PositionRows.lean), [`two_sat`](PositionClauses.lean) |
| Lemma 5 with the union of the representatives fixed | [`path_marks`](PositionLinear.lean), [`path_input`](PositionPathInput.lean) |
| Theorem 6 for paths and cycles | [`interval_rows`](PositionPathInput.lean), [`delete_iff`, `beta_maximum`, `beta_deletion`, `beta_bound`](PositionMinimum.lean) |
| Section 9 | [`one_source`](PositionSource.lean), [`Bad.collision`](PositionInsertion.lean), [`separation_bound`](PositionObstruction.lean) |
| Section 10, rank three | [`expanded_decomposition`](PositionExpansion.lean), [`four_decomposition`](PositionFour.lean), [`compatibility_decomposition`](PositionRows.lean) |

The sharpness results concern the choice of representatives only. The interval calculation measures the exact minimum number of **two-choice pending rows** to set aside for compatible assignment. The resulting 3ν + β is an upper bound on the cover number. There is no claim of equality for that cover number. These are sufficient conditions for cases of Erdős Problem 719. The general problem, the higher-rank link reduction and the unbounded example in Section 9 are outside this development.

## Reproduce

Use Python 3.10 or later, Git, and Lean 4.36.0. Start at the root of a clean checkout of this repository, with `.representatives` absent. The second checkout holds the separate proof of the earlier representative theorem and the pinned Lake project. Its revision and all proof inputs are fixed by [inputs.sha256](inputs.sha256) and the [workflow](../../../.github/workflows/positions.yml).

```sh
git clone --no-checkout https://github.com/Javilop/erdos-719-representatives.git .representatives
git -C .representatives checkout --detach dd2e7332b645d5fe838b8aece04b0dbb34fa1b85
(cd supplements/single-positions && sha256sum --check SHA256SUMS && bash -euo pipefail verify.sh)
(cd supplements/single-positions/formal-positions && sha256sum --check SHA256SUMS && sha256sum --check inputs.sha256)
cd .representatives/formal
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Finset.Card Mathlib.Data.Finset.Powerset \
  Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Fin \
  Mathlib.Data.Nat.Choose.Bounds Mathlib.Algebra.Order.Archimedean.Real.Basic \
  Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Max \
  Mathlib.Data.Fintype.Prod Mathlib.Tactic.Linarith
lake env python3 -B -u ../../supplements/single-positions/formal-positions/verify.py --fresh
```

The [verifier](verify.py) builds 60 local modules and the 41 needed modules of [the representative proof](https://github.com/Javilop/erdos-719-representatives/tree/dd2e7332b645d5fe838b8aece04b0dbb34fa1b85/formal-full) from source in a fresh directory, with one Lean thread and warnings treated as errors. It audits all 616 named theorems, including 348 here. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. It checks that 80 altered statements fail at the unchanged proof lines, then runs `leanchecker -v --fresh PositionAudit`. The alterations test sensitivity to the statements. Rejection by one proof is not a disproof of an altered statement.

The [original finite checks](../checks/verify.py) and [earlier run criterion](../lean/Intervals.lean) remain available. No Python search result is an assumption of the proofs here.

Javi Lopez directed the work and used OpenAI Codex (GPT-6) for research, proof development, coding, testing and writing. The new Lean and Python code uses the [software license](../LICENSE). The explanatory notes use the [article license](../LICENSE-DATA). The separately checked out proof retains its own [license information](https://github.com/Javilop/erdos-719-representatives/tree/dd2e7332b645d5fe838b8aece04b0dbb34fa1b85).
