# Proof guide

[Audit signatures](ComponentAudit.lean) · [Paper](../paper.tex) · [Reproduction](README.md#reproduce)

## A direct proof of Corollary 10

Read [`checkMain`](ComponentAudit.lean) first. It writes out the hypotheses on actual four-sets, including the cut condition defining a component. There is no assumption about the supports of proper subfamilies. The proof does not invoke Theorem 1.

Let *F* be a finite family of four-sets. Two rows touch when they share at least three points. A packing consists of rows in *F* with no two distinct members touching. The labels for a cover are triples. Below, a *gain* from a packing of size *m* means a packing in *F* of size *m* + 1.

### 1. Work inside one component

Join two packed rows when they share exactly two points. A [component](ComponentGraph.lean) is nonempty, closed under adjacency and connected across every nontrivial cut. A row touching two distinct packed rows forces their intersection to have size two. Consequently any row touching a component avoids all packed rows outside it.

Take a component of *s* rows using at least 2*s* points. **Every** subfamily of *k* of these rows uses at least 2*k* points. Otherwise start with a nonempty counterexample and adjoin adjacent rows until the component is exhausted. Each addition uses at most two new points, so the deficit persists. [`connected_hall`](ComponentSupport.lean) formalizes this by taking a maximal deficient subfamily.

Apply the earlier [two-copy Hall theorem](../../single-positions/formal-positions/PositionCopies.lean) separately inside each component. Each packed row *i* receives a marked pair *eᵢ*, with the marks disjoint. Denote the other pair by *dᵢ*. Marks from different components need no coordination.

### 2. Locate an obstruction

For the moment work with one family of disjoint marks. In addition to singles, the [product framework](https://github.com/Javilop/erdos-719-representatives/blob/dd2e7332b645d5fe838b8aece04b0dbb34fa1b85/formal-full/RepBase.lean) allows positions with two choices. Distinct positions must avoid each other for every choice. For the component proof there are **no** two-choice positions. The extension to products uses [`Protected`](ComponentHall.lean). A row containing a mark and touching a member of a two-choice position must touch both members of some such position. This condition depends on the marks, the positions with two choices and *F* alone.

Initially pay the two triples through *dᵢ* in each single. A row is pending if it is still uncovered and does not touch both members of a two-choice position. A contact of a pending row is a single it touches. Every contact forces the row to contain the corresponding mark. At a maximum product a pending row has one or two contacts. Call the two kinds **lone** and **double**. A double with contacts *i,j* equals *eᵢ* ∪ *eⱼ*. Both *dᵢ* ∩ *eⱼ* and *dⱼ* ∩ *eᵢ* are nonempty.

Use the earlier [assignment criterion](../../single-positions/formal-positions/GUIDE.md). Pending rows may be assigned to contacts, requiring every two rows assigned to the same contact to be compatible. Compatibility means they touch or can touch opposite members of some two-choice position. The earlier theorem turns such an assignment into a cover of cost at most three per position or a gain. Stability rules out local trades removing at most three positions and gaining one. Under stability a failed assignment yields a bad interval. Its internal contacts each join two distinct incompatible doubles. There are exterior incidences, and at each exterior incidence the double has an incompatible lone row at that contact. The [interval proof](../../single-positions/formal-positions/PositionMinimum.lean) allows cycles.

### 3. Change two rows but keep their marks

Suppose a double *t* with contacts *i,j* is incompatible with a lone row *u* at *i*. Replace the two singles as follows.

| Position | Old row | New row | Retained mark |
| --- | --- | --- | --- |
| *i* | *eᵢ* ∪ *dᵢ* | *u* | *eᵢ* |
| *j* | *eⱼ* ∪ *dⱼ* | *t* | *eⱼ* |

The replacement works because *t,u* do not touch, their contacts are confined to these two positions, and protection keeps them clear of every two-choice position. Also *u* misses *eⱼ* entirely. A shared point there would give a shared triple with *t*. [`Switch.product`](ComponentSwitch.lean) and [`Switch.after`](ComponentAfter.lean) verify the product and protection.

Now [count doubles](ComponentChange.lean). The new direction at *j* is *eᵢ*, so the only possible reciprocal partner there is *i*, whose new row misses *eⱼ*. All old doubles at *j* disappear. Any genuinely new double must involve *i* and a mark hit by a point of *u* outside the old row of *i*. Since *u* touched that row, there is at most one such point and it belongs to at most one mark.

Make this change whenever *j* had a second double. [`Switch.decrease`](ComponentDecrease.lean) proves that the count drops strictly. [`stop_reachable` and `Switches.cost`](ComponentWalk.lean) produce a terminal product in at most the initial number of doubles, with the same marked pairs and position count throughout. The original maximum property, when present, is therefore preserved.

### 4. Finish at a terminal product

If the product admits a local trade, take the gain. Otherwise suppose a bad interval remains. At an exterior incidence *i* take a double *t* and incompatible lone row *u*. The opposite contact *j* of *t* has no second double by termination. It cannot be internal to the interval and is therefore also blocked, by a lone row *v*. Now *u* misses the mark *eⱼ* contained in *v*. Thus *u,v* avoid each other. Both avoid *t* by incompatibility. They give a [three-for-two trade](ComponentGain.lean), contradicting stability.

This proves [`shield_assignment`](ComponentGain.lean) for maximum products and the more general gain-or-cover result for protected products. For components, [`ClosedRows.lift`](ComponentVicinity.lean) combines any local gain with the untouched packed rows. A row touching no packed row itself gives a gain. Otherwise union the local covers. The proof [`component_alternative`](ComponentGlobal.lean) works even for an empty family. At maximum size the gain is impossible, proving [Corollary 10](../paper.tex#L903-L907).

### A seven-point example

The choice of packed rows matters even when the marks are fixed. Write a string of digits for a set. Take packed rows 0126, 0234, 3456 with marks 01, 23, 45. Add the four rows 0123, 2345, 0156 and 1456. The touching graph of all seven rows is the cycle

```text
0126 — 0123 — 0234 — 2345 — 3456 — 1456 — 0156 — 0126.
```

The packing number is three. The two lone rows 0156 and 1456 force both doubles 0123 and 2345 onto the middle packed row, where they are incompatible. Switch to 0156, 0123, 3456, keeping 01, 23, 45. The only pending rows are now 0234 and 2345 with distinct single contacts. This example illustrates the switch and is independent of the formal proof.

## Lemma 7, with repeated values

[Lists](ForestLists.lean) have distinct indices, each with a finite set of three or four **positions**. The map π gives their values. Reusing an index of a position in different lists is harmless. To encode arbitrary lists, use pairs of a list index and a slot as positions. Equal entries still have separate slots.

A length-four list must provide two disjoint pairs, and a length-three list one pair. Tag each pair with its list index before taking any images. Acyclicity means that **every nonempty set of tagged edges uses more values than edges**. This criterion rules out loops by singletons, repeated projected edges by two-element sets, and ordinary cycles by their edge sets. For a finite forest it follows by summing the tree inequality over the components of each nonempty subgraph. [`Acyclic.forest` and `Acyclic.inject`](ForestEdges.lean) also give the simple forest and injectivity after projection.

[`list_criterion`](ForestSelection.lean) proves both directions of [Lemma 7](../paper.tex#L818-L826). Counting the [tagged pairs](ForestBatch.lean) selected by any subfamily gives necessity. Sufficiency uses induction on the number of lists.

1. For a nonempty proper subfamily with exactly one point more than its total demand, solve it, contract all its values and solve the remainder. [`Tight.remaining`](ForestCollapse.lean) proves that the remainder still satisfies the count. [`Acyclic.lift`](ForestLift.lean) restores the original values by estimating cardinalities on each contracted fibre.
2. With no proper tight subfamily, any contraction of a single pair loses at most one point. If a length-three list is present, [choose a pair](ForestAttach.lean) of distinct values there, remove the list and contract the pair.
3. Otherwise [some value occurs just once](ForestUnique.lean), by counting positions with multiplicity. In its list choose a pair of distinct values among the other three positions. [After lifting](ForestFour.lean), attach the unique value to the remaining position as a leaf.

For [Corollary 8](../paper.tex#L862-L872), the proof [`maximal_forest`](ForestMaximal.lean) only needs every row to touch a selected row. A shared triple contains one of its two disjoint selected pairs. For [Corollary 9](../paper.tex#L882-L901), [`product_forest`](ForestProduct.lean) uses any projection constant on each endpoint pair. In particular one may use the component projection. Distinct endpoint pairs must form a forest. The singles and three-point cores are indexed separately. The [projected support count](ForestProductLists.lean) is exactly the mixed list inequality. A row touching both choices of one position contains the core or both endpoints. Restoring the endpoint forest therefore covers the family by forest edges. These constructions need no triple principle. Turning an arbitrary such forest into the 3ν bound uses Theorem 1.

## Links, reductions and partitions

[`Reduction n F`](ForestReduction.lean) means that some nonempty packing of rows has a cover of its entire touching neighbourhood costing at most *n* labels per packed row. Here the rows have size *n* + 1 and the labels size *n*. [`reductions_suffice`](ForestReduction.lean) removes the neighbourhood and iterates. [`Joint`](ForestReduction.lean) records a packing and a cover of the whole family with the same cost inequality.

The [Section 18 lift](../paper.tex#L787-L816) uses the link obtained by deleting a common prefix of *k* points. Lift the packed triples and paid pairs by restoring the prefix. Also buy each label formed by deleting a prefix point from a packed row. A neighbour through the prefix is covered in the link. A neighbour missing the prefix contains one of the additional labels. The [count and both cases](ForestPurchases.lean) give [`lift_reduction`](ForestStep.lean) with cost at most *k* + 2 per packed row. This is the neighbourhood form of the link argument of Davis and contributors cited in the [source notes](../THIRD-PARTY-NOTICES.md).

For [Corollary 2](ForestCorollary.lean), keep the forest edges used in remaining rows. A [leaf](ForestLeaf.lean) gives a nonempty link whose apex is its parent. In a linked triple avoiding that parent, a witnessing edge must avoid the leaf and its parent. For the [ordered test](ForestOrder.lean), assign weights in the natural numbers. Distinct weights on the finite support encode any order there. Choose the prefix minimizing the sum of its weights. Replacing a prefix point by a lighter point in a row containing the prefix is impossible. The remaining link is therefore a subfamily of the corresponding original first link. The proof also allows ties if all eligible prefixes pass the test.

For rank *r* = *k* + 2, take all complete (*r* + 1)-sets of an *r*-graph. Use a maximum packing of them, partitioning the graph into these complete sets and the uncovered individual edges. [`rank_cost`](ForestSimplices.lean) proves the exact count *h* − *r*ν. Deleting a label cover instead leaves a graph with no complete (*r* + 1)-set. [`Joint.conclusion`](ForestRank.lean) combines the two counts to bound the partition size by the extremal number. The same partition conclusion at rank three follows from Corollary 10 without the ordered test.

## What remains of Theorem 1

[`TriplePrinciple α`](ForestLink.lean) quantifies over all nonempty families of triples. If each triple avoiding some point *a* contains an edge of a forest on the other points, there must exist a `Reduction 2` of that family. This proposition is an argument to [the conditional statements](ForestCorollary.lean). No axiom postulates it.

The original [Tables.lean](../lean/Tables.lean) uses arbitrary rows, labels and an incidence predicate. In [ForestBoundary](ForestBoundary.lean), specialize incidence to containment of a two-element set. A list packing cannot repeat a triple since each triple contains a pair. It therefore keeps its size on conversion to a finite set. For the list of payments discard nonpairs and duplicates at no increase in cost. The converse uses the lists of the two finite sets. [`tables_iff`](ForestFinish.lean) proves equivalence. The original interface takes types in the first Lean universe. This restriction applies only to the bridge.

A [finished entry](ForestBoundary.lean) consists of the original semantic bound together with the cost, grant, nonemptiness, inclusion and outside-contact hypotheses of `ForestCovers.finish`. That theorem gives the forward direction of [`finished_iff`](ForestFinish.lean). For the reverse direction, take the entire neighbourhood of the reducing packing, mark as boundary all labels in outside rows, allow no boundary use by the packing, and take zero score, no grants and no additional payments. The outside-contact test holds by definition.

Consequently [`principle_iff`](ForestFinish.lean) identifies the exact missing proof. One must construct a finished entry for every family satisfying the apex and forest condition. The semantic rules and [local turns](../lean/Turns.lean) are checked in Lean. The [finite programs](../checks/) separately test enumerations, strategies and closure of numerical tables. They supply no hypotheses to the Lean proofs. A universal classification of the remaining configurations and the integration of the numerical closure with the semantic rules would still be needed for the paper's route to Theorem 1.
