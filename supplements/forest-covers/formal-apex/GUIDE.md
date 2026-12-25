# Guide to the direct proof

[Theorem 1](../paper.tex#L60-L69) · [Direct argument](ARGUMENT.md) · [Public signatures](ApexAudit.lean) · [Reproduction](README.md)

## Read the conclusion first

Start with [`checkMain`](ApexAudit.lean#L22-L29). A row is a finite set and a family is a finite set of rows. All theorems use an arbitrary point type with decidable equality. The forest hypothesis says that the edges have size two and every nonempty edge subfamily uses strictly more points than edges. In a finite simple graph this is equivalent to acyclicity. Isolated vertices need no encoding.

The next three hypotheses specify the forest and the excluded point. The last hypothesis says every triple avoiding that point contains an edge of the forest. The conclusion first chooses a nonempty subfamily whose distinct members intersect in fewer than two points. It then chooses at most twice as many pairs covering every triple in the original family with an intersection of size at least two with some chosen member. This includes each chosen triple.

The definitions of `Reduction`, `Joint` and the touching relation are in [ForestReduction](../formal-component/ForestReduction.lean), the forest condition in [ForestLists](../formal-component/ForestLists.lean) and the premise `TriplePrinciple` of the earlier development in [ForestLink](../formal-component/ForestLink.lean). The [last step](ApexClosure.lean) proves `triple_principle` without premises on the point type beyond decidable equality. All new declarations are in `Representatives.Positions.Forests.ApexProof`.

The proof assumes failure of a reduction. Read [ApexClosure](ApexClosure.lean) from the bottom up. `Hard.no_apex` restricts the forest to active points, finds a parent with a nonempty set of leaves, and invokes `Hub.impossible`. This picks one representative per absent short middle, then applies `Routes.finish`. The latter uses both the exceptional single-path construction and the estimate for an arbitrary number of leaves.

## From the original family to the two path types

This part corresponds to Sections 2–5 of the [paper](../paper.tex).

1. [ApexGraph](ApexGraph.lean) defines the matching test `Weak`. A matching must admit a set of at most as many vertices meeting its unchosen neighbouring edges. [ApexCone](ApexCone.lean) adjoins the link centre to the matched pairs. [ApexTest](ApexTest.lean) proves that a successful test gives a reduction and hence every active link of a `Hard` family is `Rigid`.
2. [ApexHall](ApexHall.lean) and [ApexExpansion](ApexExpansion.lean) prove strict expansion of nonempty independent sets. [ApexOrder](ApexOrder.lean) and [ApexFive](ApexFive.lean) give the lower bound of five on the order and the matching complement in the equality case.
3. [ApexKonig](ApexKonig.lean) builds an equal-size vertex cover and matching in a forest. [ApexFrame](ApexFrame.lean) uses expansion to match the independent side even after forbidding one vertex outside the forest. [ApexRepair](ApexRepair.lean) combines the two assignments while preserving both saturations. The resulting [`complete_matching`](ApexComplete.lean) is also the matching observation of Section 2 of the direct argument. In `Extension G V J R`, $J$ is maximum inside $V$, $R$ runs from $V$ to its exterior, $J\cup R$ is a matching, and $2|J|+|R|=|V|$.
4. [ApexDeficit](ApexDeficit.lean) proves `Rigid.tight` for deleting at most two points from a rigid link to leave a forest. Exactly two are necessary. The forest has one fewer edge than vertex and the edges outside the matching form a second matching. [ApexLine](ApexLine.lean), [ApexChains](ApexChains.lean) and [ApexStrip](ApexStrip.lean) put the resulting path in order. A `Line` uses indices starting at zero.
5. [ApexBatch](ApexBatch.lean), [ApexRuns](ApexRuns.lean), [ApexDomains](ApexDomains.lean) and [ApexCharge](ApexCharge.lean) verify collections of disjoint matching edges and their vertex payments. An edge already chosen or disjoint from the matching needs no further payment in this test. [ApexCross](ApexCross.lean), [ApexEnds](ApexEnds.lean) and [ApexEven](ApexEven.lean) rule out an even number of path vertices. [ApexOdd](ApexOdd.lean), [ApexOddEnds](ApexOddEnds.lean), [ApexNarrow](ApexNarrow.lean) and [ApexProfiles](ApexProfiles.lean) force the odd sizes three and five and the permitted adjacencies.
6. [ApexShapes](ApexShapes.lean) gives explicit lists of all allowed edges, the required edges and the alternatives for missing edges. [ApexExact](ApexExact.lean) proves `Rigid.forms`, [ApexSymmetry](ApexSymmetry.lean) permits reversing the path and interchanging the exceptional vertices, and [ApexExtra](ApexExtra.lean) rules out the extra triple on a long terminal edge using [ApexBooks](ApexBooks.lean) and [ApexOne](ApexOne.lean).

## Interactions of two leaves

This part corresponds to Section 6 of the [direct argument](ARGUMENT.md). It proves the inputs needed from the original Lemmas 4 and 5.

* [ApexLeaves](ApexLeaves.lean) and [ApexRoads](ApexRoads.lean) choose the restricted forest and describe leaf links. [ApexDual](ApexDual.lean) assembles two link matchings, including coverage of the rows containing both centres. The edge choices for nonadjacent leaves are in [ApexNames](ApexNames.lean), [ApexShorts](ApexShorts.lean), [ApexShared](ApexShared.lean), [ApexUnequal](ApexUnequal.lean) and [ApexLongs](ApexLongs.lean). [ApexPrune](ApexPrune.lean) proves `Seed.no_tip` and removes all leaves at once. [ApexHub](ApexHub.lean) constructs the parent $y$, remaining neighbour $c$ and nonempty set $X$.
* For leaves at the same parent, [ApexTrade](ApexTrade.lean) accounts for an edge supplied by the opposite matching. [ApexEndpoint](ApexEndpoint.lean) gives disjoint endpoint sets. [ApexSupplies](ApexSupplies.lean), [ApexTerminal](ApexTerminal.lean) and [ApexInternal](ApexInternal.lean) rule out sharing a long terminal edge. [ApexMiddle](ApexMiddle.lean) rules out an edge common to two short paths.
* A short edge can coincide with a long interior edge. [ApexCrossing](ApexCrossing.lean) excludes a short $u,z,t$ alongside a long $v,u,z,s,w$ by paying the missing edges across the two stars. In the remaining orientation the short middle lies in the parent link. Thus `Hard.private_edge` gives full privacy precisely when that middle is absent from the parent link. The ordinary short choice only needs disjointness from other short paths and long terminal edges.

## The estimate for many leaves

The following dictionary tracks Sections 2–4 of the direct argument. Here $G=\Gamma_y$. The letter $R$ in the Lean code includes **all** the matching edges leaving the induced forest. The set called $R$ in the note consists only of those retained. We write $K$ for the latter below.

| Quantity | Lean expression or definition |
| --- | --- |
| $G$, $O$, $G[O]$ | `star F y`, `ordinary G a c X`, `mainGraph G a c X` in [ApexHub](ApexHub.lean) |
| Union $B$ of $G[O]$ and the path edges | `reserve F a y c X` |
| Long leaves $Z$, one short leaf per absent middle $H$, middle map $\sigma$ | [`Routes`](ApexRoutes.lean) |
| $V=O\cup H$, $T=G[V]$ | `extended G a c X H` and `induced G V` |
| Full matching $W=J\cup R$, retained exterior edges $K$, selected edges $A=J\cup K$ | [`Stage`, `retained`, `selected`](ApexStage.lean) |
| Edges of $A$ and $K$ missing $X$, denoted by $Q,E$ respectively | [`regular`, `external`](ApexLedger.lean) |
| Leaves met by $A$ and $K$, denoted by $M,N$ | `usedAt X A` and `usedAt X K` |
| Unrepresented leaves missed by the full matching, denoted by $U$ | [`missed X H W`](ApexCounts.lean) |

[ApexAvailable](ApexAvailable.lean) counts vertices of $B$ using the distinct absent short middles and an upper bound from the long middles. `Routes.bounds` gives $|B|\le |V|+|Z|$. Equality forces $c$ to occur and every long middle to be absent. [ApexRename](ApexRename.lean) and [ApexExtended](ApexExtended.lean) prove that $T$ is a forest by mapping each representative to its own absent middle, fixing the ordinary vertices. We can now use `complete_matching`.

The counting identities of [ApexCounts](ApexCounts.lean) are

$$
|Q|+|M|=|J|+|K|,\quad |E|+|N|=|K|,\quad
|R|+|H|+|U|\le |K|+|X|.
$$

The estimate counts the rows at $y$ avoiding leaves directly via $Q$. Mixed rows are counted with their leaf. `Stage.represented` gives $M\subseteq H$.

### Realizing a local choice

[`Desk` and `Spot`](ApexDesk.lean) specify the choice at the parent and one leaf. `Spot.realize` in [ApexLocal](ApexLocal.lean) proves local coverage by actual labels, including any labels granted from the parent, and checks that every packed pair away from the centres is paid. [ApexBasic](ApexBasic.lean) and [ApexOffers](ApexOffers.lean) contain the small explicit matchings.

[ApexTags](ApexTags.lean) and [ApexUnique](ApexUnique.lean) establish that distinct leaves cannot pack a common edge. The proofs use the actual sources of the edges. These include the full matching for mixed rows, private endpoints, the single representative of an absent short middle, and a possible extra choice on at most one long path.

In [ApexTickets](ApexTickets.lean) a `Ticket` for leaf $x$ records its $m_x$ packed link edges, $l_x$ extra labels and $r_x$ released payments. The set $P_0$ is empty or consists of the leaf supplying the extra unit. Writing $[S]$ for the indicator of $x\in S$, the inequality is

$$
l_x+1+[Z]+[P_0]+2[M]\ \le\ 2m_x+r_x+[N].
$$

[`Returnable`](ApexTickets.lean) requires each released payment to be an edge on the chosen path, outside $G[O]$ and on no other path. It must also avoid $E$. [ApexMany](ApexMany.lean), [ApexBook](ApexBook.lean) and [ApexAssemble](ApexAssemble.lean) combine the actual triples and labels over all leaves. `Book.cover` checks the entire touching neighbourhood. `Book.deficit` uses failure of a reduction to force a strict deficit.

### Finding the missing unit

Summing the ticket inequalities and counting the union of the paid and released pairs gives [`Book.final_score`](ApexScore.lean),

$$
2|J|+|K|+|X|+|Z|+|P_0|+|E| < 2+|E\cup B|.
$$

Thus every overlap of $E$ with $B$ counts in our favour. [`Stage.limit`](ApexEquality.lean) implies $|H|+|U|+|P_0|\le1$. When $|H|+|U|\ge1$, the same argument gives the equality consequences above and $E\cap B=\varnothing$.

* [ApexOrdinary](ApexOrdinary.lean) and [ApexOrdinaryLong](ApexOrdinaryLong.lean) construct the choices at unmatched short and long leaves. [ApexRelease](ApexRelease.lean) and [ApexMatched](ApexMatched.lean) treat matched leaves and prove the basic estimate. In particular, when the matched row is $xya$, the second row is $xuz$ and the extra pairs are $xa,xy,uz,xw$.
* [ApexBonus](ApexBonus.lean) uses one interior edge of a long path to gain a unit. [ApexChoice](ApexChoice.lean) reduces the remaining case to short paths with one passing through $c$. The single-leaf result below permits forbidding a different leaf. That leaf already exhausts the allowed number of missed leaves.
* [ApexRestore](ApexRestore.lean) reuses the discarded match at the chosen leaf. The endpoint and middle cases supply the same extra unit. [ApexClosure](ApexClosure.lean) applies the estimate again to finish the contradiction.

## A single short path through the remaining neighbour

Section 5 of the direct argument returns to the ordinary induced forest $G[O]$. [ApexCentral](ApexCentral.lean) and [ApexMargin](ApexMargin.lean) account for its edge payments and the pairs at $y$. [ApexSelection](ApexSelection.lean) specializes the matching observation.

* When $c$ is the middle, [ApexMiddlePlans](ApexMiddlePlans.lean) and [ApexMiddleCase](ApexMiddleCase.lean) forbid $a$ if $xya$ is present and $c$ otherwise. If $x$ is matched to an endpoint and $xac$ is missing, the edge at $a$ and the opposite endpoint is available. If $x$ is free, the row on the forbidden point supplies the mixed match.
* When $c$ is an endpoint, write the path as $c,z,w$. [ApexEndpointPlans](ApexEndpointPlans.lean) and [ApexRepriced](ApexRepriced.lean) distinguish the uses of $zw$. [ApexDiscount](ApexDiscount.lean) proves that a shared vertex of two available residual edges saves one payment. [ApexSelected](ApexSelected.lean) reduces the outstanding case to a path with at most one exterior match. In particular, if $xya$ is present and $a$ is occupied then $c$ is free.
* [ApexResidual](ApexResidual.lean) and [ApexSmall](ApexSmall.lean) deal with a residual edge at $z$ or $w$ and with the path on two vertices, respectively. If the matching must be changed, [ApexExpose](ApexExpose.lean) exposes a prescribed vertex of the larger independent side. The odd positions in the note have even indices here. [ApexSwitch](ApexSwitch.lean) uses strict expansion to find an edge to $a$ and free $c$. [ApexSingle](ApexSingle.lean) concludes `Hub.single_short`.

## Applications and scope

[ApexResults](ApexResults.lean) instantiates the earlier [iteration](../formal-component/ForestStep.lean), [forest corollaries](../formal-component/ForestCorollary.lean) and [ordered test](../formal-component/ForestRank.lean). `joint_optimal` gives a minimum cover and compares its size to the maximum packing. The empty family is allowed for this step. `four_bound`, `corollary_eight` and `corollary_nine` prove the inequalities with their original hypotheses. The corresponding decomposition results construct partitions when the family of four-sets consists of the tetrahedra on the input triples.

The higher-rank tests require suitable triple links, either in every nonempty subfamily or at the first prefixes for a given weight. Those assumptions are visible in [ApexAudit](ApexAudit.lean). The proof does not establish them for arbitrary inputs.

The [independent examples and controls](witnesses.py) are intended for checking the written choices. The [Lean verifier](verify.py) builds its own import graph, audits every named theorem, tries altered signatures and runs the fresh replay when invoked with `--fresh`. It never imports results from the examples, the old numerical induction or the table semantics.
