# Reading the proof

The [article](../paper.tex) supplies the numbering. [PositionAudit](PositionAudit.lean) gathers the review statements. All sets in the proof are finite. The ground type requires decidable equality and can be infinite. In Lean, `#A` counts the elements of `A` and `ground A` is the union of its rows.

## Inputs and outputs

The [pinned representative proof](https://github.com/Javilop/erdos-719-representatives/tree/dd2e7332b645d5fe838b8aece04b0dbb34fa1b85/formal-full) supplies the following objects.

* `Input F A J` consists of a family of four-sets, its singleton positions and its paired positions. Each pair is written as two actual rows. `checkMain` expands every condition, including avoidance between distinct paired positions.
* `Marks A mark` gives a two-subset of each single, with disjoint choices across singles. `NoRecip A mark` requires, for any two distinct singles, that one choice miss the other row. `Good A` asks for both properties.
* `Product F S P` uses equivalent coordinates. At a single `i` the two components are the representative and the two remaining points. At a pair they are the common triple and the two alternative points. `Input.attach` and `Groups.attach` convert the input, with `Input.count` and `Marks.count` preserving the number of positions.
* `FullOutcome F m` is a packing of size *m* + 1 or a cover of *all* rows by at most 3*m* triples. The first outcome is impossible for a maximum product. `Stable` rules out specified small improving exchanges. The earlier theorem `stable_or_gain` and [`maximum_stable`](PositionAssignment.lean) justify each use of stability.

## Section 1 and Theorem 1

[PositionCopies](PositionCopies.lean) uses two copies per row in the finite Hall theorem from Mathlib. For any set of copies, the number of copies is at most twice the number of represented rows. This proves existence of disjoint representatives under the union bound of 2*s* for every *s* rows. Counting chosen points gives the converse. [PositionPoint](PositionPoint.lean) also proves the version with a forbidden common point and 2*s* + 1 for every nonempty subfamily.

[PositionExpansion](PositionExpansion.lean) removes a row with at least two private points and adds it back with two of them selected. This only uses the 5*s*/2 inequality for subfamilies with at most one private point in each row. [PositionCount](PositionCount.lean) counts incidences in such a remaining family. Under that inequality each row has exactly one private point, and every other point occurs exactly twice.

Here is a short way to finish the selection. Regard every shared point as an edge between its two rows and identify edges with the same pair of endpoints. Each row still has at least two neighbors, since its three shared points cannot all be in one other row. In any collection of rows the incident edges count at least twice as many incidences as rows, with at most two incidences per edge. Hall therefore matches the rows to distinct unordered pairs of incident rows. Select the private point and one point of the matched edge. Reciprocal choices would use the same matched edge twice. See [PositionHall](PositionHall.lean) and [PositionMarks](PositionMarks.lean).

## Theorem 2

The sharpness proof constructs minimally obstructed examples on **every even number of rows from six onwards**. For *s* rows the support has (5*s* − 2)/2 points, every proper subfamily satisfies the full expansion inequality, and no point occurs more than twice.

The starting six rows in [PositionSharpBase](PositionSharpBase.lean) are

```text
0 1 2 3      2 6 7 8        3 6 7 9
0 1 4 5      4 10 11 12     5 10 11 13
```

The two rows in the first column share a pair. To avoid a reciprocal choice, one must choose both of its remaining points. In either line at least one of the other two rows must use its connector to the first column, since each has only one private point and they share their central pair. This is impossible by disjointness. [PositionSharpStart](PositionSharpStart.lean) proves this argument. The finite size, incidence and proper-subfamily checks at the starting example use kernel evaluation.

For an induction step take a point *x* on exactly two rows and write one of the rows as *U* ∪ {*x*}. Replace it by *U* ∪ {*y*} and insert the rows *D* ∪ {*x*, *a*} and *D* ∪ {*y*, *b*} with a fresh pair *D* and fresh points *y*, *a*, *b*. [PositionStep](PositionStep.lean), [PositionShape](PositionShape.lean) and [PositionTwice](PositionTwice.lean) verify all incidences and supply a new point for repetition. The inserted pair must use at least one connector. This stops simultaneous use of both connectors by the outside rows, so any good choice on the new family would restrict to a good choice after identifying *y* with *x*. See [PositionRestore](PositionRestore.lean) and [PositionSharpBad](PositionSharpBad.lean).

[PositionSharpGround](PositionSharpGround.lean) and [PositionSharpProper](PositionSharpProper.lean) count support, separating zero, one and two inserted rows. Exactly five points and two rows have been added to the whole family. [PositionChains](PositionChains.lean) iterates and uses Theorem 1 on every proper subfamily. [PositionSharpness](PositionSharpness.lean) obtains the exact statement for each real constant below 5/2.

## Theorem 3

[PositionFour](PositionFour.lean) uses no classification table. Write an arc from *t* to *u* if one can choose two points of *t* missing both other rows. A two-step path on three distinct vertices suffices. Use the two arc choices, choose the third row's points to miss the second and the last row's points to miss the third. [PositionChain](PositionChain.lean) checks all pairs.

If a row has two private points, delete it and use the earlier result for three rows. Otherwise, with at least nine points, the number of rows without a private point plus the number of points occurring at least three times is at most two. A private row has an arc both ways with some other row. Otherwise its points of multiplicity two would have to lead to distinct rows without private points, exceeding that bound. With no two-step path, [PositionCycle](PositionCycle.lean) then leaves at most one row without a private point.

Consequently any point shared by just two rows crossing from the isolated pair to the other pair would give a two-step path. A point shared by three or more rows already belongs to one pair's intersection. Thus [PositionCut](PositionCut.lean) puts the support in the private points and two pairwise intersections, of total size at most 4 + 2 + 2. [PositionEight](PositionEight.lean) realizes the obstruction at eight.

## Theorem 4 and compatible assignments

[PositionPending](PositionPending.lean) defines the remaining rows after the initial purchases and the removal of blockers of paired positions. [PositionAssignment](PositionAssignment.lean) and [PositionRows](PositionRows.lean) relate the product coordinates to `Waiting`, `Joinable` and `RowAssignment` on the original rows. These tests are explicit in `checkAssign`.

The proof reuses the full local classification, exchange and payment results of the pinned representative proof. In particular its `RepMixed` controls competing sources after the improvement test. The changes needed for rows with two choices are as follows.

1. [PositionBroad](PositionBroad.lean), [PositionHelpers](PositionHelpers.lean) and [PositionPool](PositionPool.lean) strengthen purchases at unlabelled pairs to serve every relevant head. Labelled pairs retain the earlier obligations. The reserve costs at most two faces per single and three per pair, including the paired cores.
2. At a single, an assigned pending row consists of the representative, one of two directions and an outside tip. Two such rows on opposite directions with distinct tips avoid each other. Compatibility gives a paired witness. The earlier classification supplies either a direct demand or a head. At a labelled pair a head with the relevant tips is local, since a second contacted single would have to use a point of its own direction as a representative. [PositionLocality](PositionLocality.lean) formalizes this step and proves the reserve pays at least one of the two tips.
3. [PositionLast](PositionLast.lean) therefore finds either a common direction or a common tip on the surviving assigned rows at each single. One more triple suffices. Rows explicitly skipped cost one additional face apiece.

[PositionContacts](PositionContacts.lean) and [PositionDouble](PositionDouble.lean) count single contacts. Under stability every pending row touches one or two singles. Two contacts force the entire union of the representatives, with reciprocity. The converse also holds for every nonblocking row of the indicated form. At a single there are at most two such rows. [PositionClauses](PositionClauses.lean) proves equivalence to the Boolean clause system and gives a quadratic bound on its size.

## Lemma 5

[PositionPath](PositionPath.lean) expresses a union of paths and isolated vertices by maximum degree two and the existence of a vertex of degree at most one in every nonempty induced subgraph. If this condition fails, [PositionOrbit](PositionOrbit.lean) extends a longest non-backtracking trail and obtains a permutation with no cycles of length one or two.

For the reciprocal graph rotate the choices on that permutation, taking each row minus its successor. [PositionMutual](PositionMutual.lean) and [PositionSpin](PositionSpin.lean) show that the row is contained in the union of the old representatives of the vertex, its predecessor and its successor. [PositionRotate](PositionRotate.lean) proves disjointness of all new representatives and equality of their union with the old one. A new reciprocal neighbor on the rotated vertices must lie two steps away in both directions. Each rotated vertex has new degree at most one, and outside degrees cannot increase. See [PositionRotateDegree](PositionRotateDegree.lean). Minimizing the degree sum at fixed union gives [`path_marks`](PositionLinear.lean). [PositionPathInput](PositionPathInput.lean) transfers this to the actual product. All pending rows are computed from the resulting representatives.

## Theorem 6 and the cyclic extension

The key is a matching problem on pending rows with two contacts. The proof works with arbitrary fixed representatives, before or after rotation.

* A one-contact row is forced. All forced rows at the same single are compatible under stability. A contact of a two-choice row is **open** if every forced row at that single is compatible with it.
* At each single, give two incompatible incident two-choice rows the same resource. All other rows there obtain individual resources. Each resource identifies its single. Only open contacts can use their resources. [PositionSlots](PositionSlots.lean) verifies this encoding and the limit of two users per resource.
* If the skipped set consists of two-choice rows, [PositionMatchRows](PositionMatchRows.lean) proves that a compatible assignment on the remainder is exactly a matching of the remaining two-choice rows to distinct available resources.

A deficient set has fewer available resources in its union than rows. In a minimal deficient set the deficit is exactly one and each resource occurs twice. Otherwise one could remove a row and keep the deficit. Since each resource has at most two users globally, the set is closed under sharing a resource. It is also connected under sharing, since any disconnected split would be a union of two nondeficient sets with disjoint resources. Hence distinct minimal deficient sets are disjoint. See [PositionMatch](PositionMatch.lean), [PositionDistinct](PositionDistinct.lean) and [PositionTransversal](PositionTransversal.lean).

[PositionInterval](PositionInterval.lean) records a nonempty interval by its rows *B* and the set *I* of internal joins. Each join links two incompatible rows through their common contact, the rows are connected by the selected joins, and |*I*| + 1 = |*B*|. On a path this says exactly that the rows are consecutive in a run. At the two unjoined ends both choices must be blocked for the interval to be bad. On a cycle this definition also allows the full cycle cut at one vertex. [PositionEndpoints](PositionEndpoints.lean) and [PositionBoundary](PositionBoundary.lean) prove there are exactly two unjoined incidences and that their vertices are distinct on paths. A single row with both ends blocked is included.

Every bad interval is deficient since its open choices use at most one resource per internal join. Conversely the resources of a minimal deficient set supply its internal joins. Each such resource is used twice, two cannot give the same join, and no open choice is left outside the joins. This proves [`Critical.bad`](PositionCore.lean).

Thus one must hit every bad interval and it suffices to hit every minimal deficient set. One deletion in each such set is optimal by disjointness. These sets themselves are disjoint bad intervals, and any family of disjoint bad intervals requires at least one deletion per interval. [PositionMinimum](PositionMinimum.lean) proves that the two optima agree, that no deletion is required exactly when there are no bad intervals, and that τ ≤ 3ν + β for maximum products. The definition of β counts minimal deficient sets, and `beta_attained` and `beta_maximum` prove the interpretation as a maximum over interval families.

## Sections 9 and 10

[PositionSource](PositionSource.lean) proves sufficiency of one location for local rows per linked run. The same holds if one assumes one such location per entire path. This includes the stated private-replacement consequence by [`private_packing`](PositionObstruction.lean).

[PositionIndependent](PositionIndependent.lean) gives a counting inequality for arbitrary pairwise incompatible pending rows. [PositionCollisions](PositionCollisions.lean) and [PositionBlocker](PositionBlocker.lean) prove independence of the interval rows. If neither outer blocker has a witness with a nonincident interval row, adjoining both blockers would violate the counting inequality unless the blockers are compatible. [PositionInsertion](PositionInsertion.lean) proves precisely this obstruction. [PositionObstruction](PositionObstruction.lean) gives the sufficient condition in terms of local touches and witnesses across disjoint contacts.

Finally [`checkErdos`](PositionAudit.lean) expands the partition conclusion for the family of all tetrahedra in a simple triple system. It invokes the earlier extremal-number and decomposition proof only after establishing the appropriate cover bound. Each tetrahedron contributes one part in place of four distinct triples. The other triples are individual parts.
