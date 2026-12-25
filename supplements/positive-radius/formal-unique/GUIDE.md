# Proof guide for Theorem 2

The public entry point is [`checkUnique`](UniqueAudit.lean). It gives an actual cover of any finite four-uniform family under the hypothesis that every position of every maximum packing admits exactly one private replacement. [`four_extrema`](UniqueConclusion.lean) extracts both extrema. The proof uses [the notation of the article](../paper.tex) with a few changes to simplify the finite verification.

## 1. Why the finite case splits are valid

For a fixed maximum packing $M$, freeze all positions outside $I$. The remaining family consists of rows avoiding the frozen rows. In [`Opt.on_subset`](UniqueFamily.lean) a maximum packing of that remaining family extends by the frozen rows, and its private replacements are exactly the ones available before the extension. This transfers universal uniqueness to the smaller family.

If a packing one short of maximum has any extension, it has exactly two. [`Extends.singleton`](TwoExtensions.lean) proves this after fixing the first extension. Another extension must touch the first one, since otherwise the packing would be too large. It is therefore a private replacement, and the hypothesis supplies exactly one.

[`in_dictionary`](UniqueBoard.lean) shows that the finite extension list at a board is exhaustive. A row avoiding the frozen exterior must touch at least one original position. A row with one owner is the representative itself or its unique replacement. A row with two owners is encoded by a joint mask, using the earlier [coordinate proofs](../../private-steps/formal-closure/). This argument includes rows with more owners as well.

[`steps_sound`](UniqueTree.lean) checks a tree by induction. A node may reach a stated list of required rows, contradict maximality, exhibit three distinct extensions, or branch on the second extension. In the last case **every** possible second choice must have a successful child. The dictionary may contain extra possibilities. No omitted row is inferred absent. The bounds on depth and support are restrictions on certificates accepted by the checker, with no restriction on the input family.

[UniqueTables](UniqueTables.lean) contains the actual certificates. [UniquePairs](UniquePairs.lean) and [UniqueMixed](UniqueMixed.lean) apply them to every admissible identification of coordinates at a centre. Two A edges there close to an A triangle. Two B edges close to a B triangle and force additional rows. A mixed centre fixes the directions and has two degree-one ends. [`division`](UniqueDivision.lean) partitions the packing into closed components of [six shapes](UniqueShapes.lean). No connectedness assumption is imposed on the input.

## 2. Simultaneous local choices

[`best_exists`](UniqueBest.lean) chooses a maximum packing maximizing the number of ordered pairs of touching private rows, including the diagonal. The diagonal is constant on maximum packings. A [roster](UniqueRoster.lean) records representatives and private rows. A [walk](UniqueWalk.lean) can change a representative to a row used in the preceding roster and specify new private choices. Each step must preserve the component size, avoid the frozen exterior and have at least its original internal score.

[`parallel`](UniqueProduct.lean) proves compatibility by induction on the sum of walk lengths. When testing a used row of one component against a representative of another, roll back only the latter component. For an original representative the exterior condition is enough. Thus the union of the rosters has valid representatives and private choices. Any contact between private choices from different components would add to the internal scores, contradicting the original maximum. This last comparison is [`Consistent.peak`](UniqueScore.lean). [`pairwise_choices`](UniqueProduct.lean) consequently forbids a shared triple between used rows in different components.

For a target $t$, a component is free if some available roster avoids $t$ at every representative. Otherwise it blocks $t$. If all components were free their choices would combine and allow $t$ to enlarge the packing. A light blocker has a roster with one exceptional position, where $t$ differs from both rows of that position. If all other components were free, $t$ would supply an extra private replacement there. These are [`blocker` and `second_blocker`](UniqueBlock.lean).

A mark is a point $a$ of $t$ for which $t\setminus\{a\}$ is contained in some used row. Different components have disjoint mark sets. The local [invoice](UniqueInvoice.lean) must cover each target, make it free, or prove that it is light with at least two marks. With exactly two marks it must list the request $(t\setminus\mathrm{marks},\mathrm{marks})$. Hence an uncovered target requires two opposite labels, by [`flip_label`](UniqueMarks.lean). Conversely it is sufficient to pay each such pair once. The proof needs no assumption that a roster list enumerates all possible local states.

## 3. Small components and arbitrary outside vertices

The central representative has mask 29 and its private row 30. Masks 1 and 2 name the deleted and inserted points. Other coordinates have weights 4, 8, 16, 32, 64. [UniqueCharts](UniqueCharts.lean) and [UniqueSmall](UniqueSmall.lean) turn actual small components into these coordinates. For each of the following seven cases the checker verifies the row choices, every step of the walk, the available faces, all projected targets and the price. Follow [`accepted`](UniqueStates.lean), [`price_from_masks`](UniquePrices.lean), [the concrete lists](UniqueCases.lean) and [their interpretation](UniqueOffers.lean).

| Sheet | Positions | Initial purchases | Possible remaining requests |
|---|---:|---|---|
| `single1` | 1 | 28 | $U_1$, called `hand` |
| `aCycle` | 2 | 13, 26, 49 | none |
| `aGrid` | 2 | 19, 25, 26 | $U_2$, called `pivot` |
| `bCycle` | 2 | 28, 56, 88 or 25, 26, 88 | $V_2$, called `ring` |
| `bGrid` | 2 | 28, 56 | $V_1$, called `grid` |
| `path3` | 3 | 19, 21, 22, 56, 84 | none |
| `aTriangle` | 3 | 11, 19, 25, 26 | none |

Every target is projected onto the support. [`project` and `near_projection`](UniqueSupport.lean) prove that the projection exists and preserves every tested contact, regardless of the names and number of vertices outside the support. A small projection must already contain a purchase or be avoidable by some roster. Only a projection of size four may use the light-blocker branch. [`visible_marks`](UniqueScreen.lean) turns the corresponding mask witnesses into actual marks. All table acceptances and the [twelve malformed examples](UniqueAudit.lean) use `decide +kernel`.

## 4. A single argument for every large B component

Let $H_i$ be the three points of the original row that survive its private change. Let $D$ consist of the common inserted point and the point deleted at each position. The $t$ deleted points are distinct, and $|D|=t+1$. For any two different positions choose a third. The forced rows from the B triangle show that **every** row $H_i+x$ with $x\in D$ is available and avoids the frozen exterior. See [`column_data`](UniqueColumns.lean).

Assign distinct columns to positions and keep one spare. At each position use the spare as the private choice. [`Spread.local_state`](UniqueSpare.lean) verifies this roster. Exchanging a column with the spare is a valid step. To prescribe a spare $c$ and place $d\ne c$ at position $i$, first free $d$, exchange with $i$, then free $c$. The last exchange preserves $i$. See [`Ready.prescribe`](UniqueExchange.lean).

Buy each $H_i$. Any missed target which cannot be avoided uses two distinct columns. Free one of them. A contact now forces the other column and puts the remaining two target points in the corresponding base, outside $D$. Moving that second column to any prescribed position proves that the remaining pair belongs to every base. Both column points are marked and the target is light. [UniqueDemand](UniqueDemand.lean) and [`Ready.core`](UniqueCommon.lean) prove these steps. The common pair, if it exists, is unique since two different packed rows meet in only two points. This proves the grid invoice without needing separate classifications of the families of triples $H_i$.

## 5. One common order and integer budgets

An allowance is measured in thirds of one face. If a component has size $t$ and makes $b$ initial purchases, the certificate must leave its stated allowance $m$ with $3b+m\le5t$. The allowances of `hand`, `pivot`, `grid` and `ring` are respectively $2,1,2t,1$.

Two possible common pairs at a U component intersect and its complementary pair is fixed. Two different neighbours would therefore use a common triple, forbidden by [`Real.unique`](UniqueMarks.lean). Thus a U component has at most one neighbour, with a unique request if both ends are U. A pivot pays its U neighbour by its alternative invoice. For two hands we assign the request by the common order, so each spends at most half a face on average. A U component attached to a V component transfers its allowance to that V component. [`Market.balance`](UniqueRouting.lean) proves that the total credits and debits agree.

[`orders_exist`](UniqueOrders.lean) uses permutations of a finite support, extended by a constant value outside it. Three facts suffice. A point precedes a fixed disjoint pair in exactly a third of all orders. One pair has its minimum before another disjoint pair in at most half the orders. Two disjoint pairs both precede a third disjoint pair in at most a third of all orders. The bijections in [UniqueThird](UniqueThird.lean) and [UniqueLast](UniqueLast.lean) prove these comparisons with natural-number sums. No independence hypothesis enters.

For two V components, pay at the endpoint where the complementary pair contains the least of the four points. In a grid let $s$ be the transferred allowance. If $s\ge t$, buy all columns except one. Otherwise, first buy every column preceding the common pair. At a hand buy all late points of the relevant triple in $D$ except one. For $z\le3$ late points this costs at most $2z/3$. At a pivot buy the fixed point if it is in $D$ and late. [`buy_cost`](UniqueExtras.lean) proves that three times the mean extra cost is at most $t+1+2s\le2t+s$. [UniqueGrid](UniqueGrid.lean) handles both ranges.

For a ring we need only **two** disjoint possible omissions, each backed by its own invoice for three purchases. An extra face suffices if both requests are required here. When $s\ge2$ that cost fits. For $s=1$ the sole attached U component cannot request both disjoint pairs, so one must be assigned by the common order, with probability at most one half. For $s=0$ both must be assigned by the order, with probability at most one third. This is [UniqueRing](UniqueRing.lean).

Finally [`invoices` and `Market.cover`](UniqueAverage.lean) sum the inequalities, cancel transfers and select one order at or below the mean. Every opposite pair has a paying endpoint by [`Market.assigned`](UniqueRouting.lean). The union is a cover of the desired cardinality.

## 6. Sharpness and the application

[UniqueSeven](UniqueSeven.lean) identifies seven-bit vectors with subsets of `Fin 7`. [UniqueFaces](UniqueFaces.lean) proves that every deletion list is the entire family of triples of a row and translates arbitrary triple covers into lists. [UniqueTriples](UniqueTriples.lean) and [UniqueReplacement](UniqueReplacement.lean) prove that any packed triple can be ordered with a chosen position last and that its alternative in the list representation is exactly its private replacement. [UniqueExamples](UniqueExamples.lean) now applies the earlier [Sharp.lean](../lean/Sharp.lean) certificates directly to the new finite-set statements.

Tagged copies have additive packing numbers. Every maximum packing is maximum on each slice, and a private replacement stays in its own slice. Triple covers restrict to those slices as well. A tetrahedron in the union has just one tag because any two vertices lie in a common face. The argument runs from [UniqueCopies](UniqueCopies.lean) through [UniqueSlicing](UniqueSlicing.lean), [UniqueDisjoint](UniqueDisjoint.lean), [UniqueAdditive](UniqueAdditive.lean) and [UniqueSharp](UniqueSharp.lean).

In [UniquePartition](UniquePartition.lean) each packed tetrahedron accounts for four distinct input triples. Together with the leftover triples they give a partition with $p+3\nu=h$. In [UniqueApplication](UniqueApplication.lean) deleting a cover leaves a tetrahedron-free triple system on the same vertices, giving $h\le T_3(n)+\tau$. Combining the inequalities proves both application bounds in Section 10.
