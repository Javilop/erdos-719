# A component test for coverings of four-sets

[Statements](ComponentAudit.lean) · [Proof guide](GUIDE.md) · [Paper](../paper.pdf) · [Workflow](../../../.github/workflows/component.yml)

This directory gives a Lean 4.36.0 proof of **Corollary 10** of Javi Lopez's [*Forest covers of triples and four-sets*](../paper.tex#L903-L907). In a finite family of four-sets, take a maximum packing of size ν. Join two packed rows when they share two points. If each component of *s* rows uses at least 2*s* distinct points, at most **3ν triples** cover the whole family.

The proof changes two packed rows at a time and keeps their marked pairs. It works independently of the paper's triple reduction theorem, forest pairing construction and numerical tables. Applied to the tetrahedra of a triple system, it gives an actual partition and the required extremal bound. These are sufficient conditions for cases of Erdős Problem 719. The general problem stays open here.

## Results and dependencies

The [audit file](ComponentAudit.lean) gives compact statements for review. The namespaces are `Representatives.Positions` and its subnamespace `Forests`.

| Result | Main declarations | Depends on Theorem 1 |
| --- | --- | --- |
| Corollary 10, including a gain-or-cover result for any packing | [`component_alternative`, `component_bound`, `component_decomposition`](ComponentGlobal.lean) | No |
| Bounded number of switches, retaining all marks | [`Switches.cost`](ComponentWalk.lean), [`shield_assignment`](ComponentGain.lean) | No |
| A sufficient condition for products with two-row positions | [`protected_alternative`, `protected_bound`](ComponentHall.lean) | No |
| Lemma 7, with repeated values and tagged pairs | [`list_criterion`](ForestSelection.lean), [`Acyclic.inject`, `Select.lift`](ForestEdges.lean) | No |
| Forest constructions for Corollaries 8 and 9 | [`maximal_forest`](ForestMaximal.lean), [`product_forest`](ForestProduct.lean) | No |
| Lifting a neighbourhood reduction and constructing the partition | [`lift_reduction`](ForestStep.lean), [`Joint.conclusion`](ForestRank.lean) | No |
| Equivalence with the earlier Lean formulation of completed table entries | [`tables_iff`, `finished_iff`, `principle_iff`](ForestFinish.lean) | No |
| Corollaries 2, 8 and 9, including their tetrahedron applications | [`forest_bound`, `maximal_bound`, `product_bound` and the three decompositions](ForestCorollary.lean) | Yes |
| Ordered links in higher ranks | [`ordered_bound`](ForestOrder.lean), [`ordered_decomposition`](ForestRank.lean) | Yes |

For the last two rows the explicit argument [`TriplePrinciple α`](ForestLink.lean) is the neighbourhood reduction in Theorem 1. Its structural analysis and the full passage from local strategies to reductions for **all** eligible triple families are outside this proof. The older checks are rerun separately. The [guide](GUIDE.md) explains the exact remaining obligation and distinguishes it from the table semantics. The auxiliary pairing argument in Section 20A and the example families in Sections 21–23 are also outside this development.

## Reproduce

Use Git, Bash, Python 3.10 or later, a C++17 compiler and Lean 4.36.0. Start at the root of a clean checkout with `.representatives` absent. The commands below use GNU `sha256sum`.

```sh
git clone --no-checkout https://github.com/Javilop/erdos-719-representatives.git .representatives
git -C .representatives checkout --detach dd2e7332b645d5fe838b8aece04b0dbb34fa1b85
(cd supplements/forest-covers && sha256sum --check SHA256SUMS && bash -euo pipefail verify.sh)
(cd supplements/forest-covers/formal-component && sha256sum --check SHA256SUMS && sha256sum --check inputs.sha256)
cd .representatives/formal
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Finset.Card Mathlib.Data.Finset.Powerset \
  Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Fin \
  Mathlib.Data.Nat.Choose.Bounds Mathlib.Algebra.Order.Archimedean.Real.Basic \
  Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Max \
  Mathlib.Data.Fintype.Prod Mathlib.Tactic.Linarith
lake env python3 -B -u ../../supplements/forest-covers/formal-component/verify.py --fresh
```

The [input manifest](inputs.sha256) pins the paper, its checks, the earlier proofs, the Lake lock and the toolchain. The [verifier](verify.py) builds 119 modules from source in a temporary directory, using one Lean thread and treating warnings as errors. These comprise 38 files here, [Tables](../lean/Tables.lean) and [Turns](../lean/Turns.lean) unchanged, 38 [single-position modules](../../single-positions/formal-positions/) and 41 modules of the [representative proof](https://github.com/Javilop/erdos-719-representatives/tree/dd2e7332b645d5fe838b8aece04b0dbb34fa1b85/formal-full).

The verifier requests an axiom report for each of the 700 named theorems, including 220 here. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. It also checks that 106 altered signatures fail with type mismatches at unchanged proof lines, then runs `leanchecker -v --fresh ComponentAudit`. The alterations test sensitivity to the statements. Rejection by a particular proof does not disprove the altered claim.

Javi Lopez directed the work and used OpenAI Codex (GPT-6) for research, proof development, coding, testing and writing. See the [mathematical sources](../THIRD-PARTY-NOTICES.md), [software license](../LICENSE) and [article license](../LICENSE-DATA). The separately checked out proof retains its own [license information](https://github.com/Javilop/erdos-719-representatives/tree/dd2e7332b645d5fe838b8aece04b0dbb34fa1b85).
