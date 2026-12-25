# Why six changes suffice

The [statement](README.md) applies to arbitrary families of four-sets, including the empty family. The [Lean formulation](RadiusAudit.lean) starts with a maximum packing $M$. Write $d(M,N)=|M\setminus N|$ for equally large packings. We use both uniqueness in the radius-six ball and local maximality of the private contact count in that ball.

The proof below describes the changes to [the proof of Theorem 2](../formal-unique/GUIDE.md). In that argument a maximum of the contact count over all maximum packings is used for independence. Uniqueness over all maximum packings is also used to rule out unpaid rows with only one obstruction. These uses call for separate bounds on the number of changes.

## 1. Three positions for the incidence tests

Fix $I\subseteq M$ with $|I|\le 3$ and keep the other representatives fixed. Write $F[I]$ for the rows avoiding all the fixed ones. Then $I$ is a maximum packing of $F[I]$. Any maximum packing there extends by the fixed representatives to one in $F$ at distance at most three. For every position in the smaller packing, both its membership and its entire list of private replacements are preserved under extension. Hence every maximum packing of $F[I]$ has unique replacements at all its positions.

This gives the [restricted hypothesis](UniqueFamily.lean) used in [the two-extension argument](TwoExtensions.lean) and [the dictionary of possible rows](UniqueBoard.lean). The finite tests involve at most three positions. [The same incidence certificates](../formal-unique/UniqueTables.lean) yield the original [division](../formal-unique/UniqueDivision.lean) into components. These include the singletons, the two types of edges, the mixed three-position path, the A triangle and the complete B components of unrestricted size.

## 2. Two components suffice for independence

A [roster](UniqueRoster.lean) is a set of representative and private pairs. Its score counts ordered contacts among the second entries. A [walk](UniqueWalk.lean) starts with the original roster of a component $I$. At each step the new representatives come from rows of the preceding roster. They form a packing of the same size, with a specified private choice per representative. Both entries of each pair avoid all original representatives outside $I$. The score at every step is at least the initial internal score of that component.

We add a restriction at every step, including the intermediate ones. At most **three** of the original representatives of $I$ may be absent. Steps in this argument are changes of rosters. A step may move several representatives. The [small sheets](UniqueStates.lean) satisfy the bound by their size. Section 4 below deals with the complete B components.

Test any two components $I,J$ at chosen stages of their walks. Keep all other components at their starting rosters. The union of the representatives is missing at most $3+3=6$ members of $M$. We claim that every row used in one component avoids every row used in any other component.

Induct on the sum of walk lengths. First compare any used row of one component with a representative of a second component. If the second component is at its start, the outside-avoidance condition applies. Otherwise roll back the second walk by one step. The representative was a used row there, so the induction hypothesis applies. Consequently the union has valid representatives and private choices.

The representatives form a maximum packing in the tested ball. Its private choices are unique there. The score of this roster therefore equals the [contact count in the statement](RadiusSix.lean). The original score was a sum over components. The new internal scores are each at least the original ones. Any cross-component contact between private choices would strictly increase the total above the allowed maximum. Thus no such contact exists. This proves the claim at the current stage.

See [`Consistent.peak`](UniqueScore.lean) and [`parallel`](UniqueProduct.lean). Applying the claim separately to any two selected components proves pairwise compatibility for arbitrarily many simultaneous choices. Such a simultaneous packing may be far from $M$. Its cardinality is still $|M|$. We have made no uniqueness assumption at a distant packing.

## 3. Charge changes to faces of the target

Fix a target row $t$. For each component $I$, mark a point $a\in t$ if the face $t\setminus\{a\}$ is contained in any row of any available roster of $I$. Write $q_I$ for its number of marks. Distinct components have disjoint mark sets by Section 2, so $\sum_I q_I\le 4$.

Relative to a target, a component is **free** if some available roster avoids $t$ at every representative and misses at most $2q_I$ original representatives. Otherwise call it a blocker. If all components were free, their choices would combine and allow $t$ to enlarge the packing. This only uses maximum cardinality.

For a target escaping the initial purchases, the [local certificates](UniqueInvoice.lean) give each blocker $I$ at least two marks and a **light** witness. The light roster misses at most two original representatives. It avoids $t$ at every representative except possibly one designated position, where $t$ differs from both its representative and private choice.

Suppose there were only one blocker $I$. Combine its light roster with the free rosters of every other component. The number of missing original representatives is at most

$$
2+\sum_{J\ne I}2q_J \ \le\ 2+2(4-q_I)\ \le\ 6.
$$

The resulting packing is maximum. The target must touch the designated representative since otherwise it could be added to the packing. It is an extra private replacement there, contradicting uniqueness in the radius-six ball. This argument is [`within_six` and `second_blocker`](UniqueBlock.lean).

Every unpaid target now has two blockers, each with exactly two marks. The two labels are opposite, as in [the original proof](../formal-unique/UniqueMarks.lean). The original assignment of requests by one common order and its averaging bound are unchanged. They yield a cover $C$ with $3|C|\le 5|M|$.

## 4. Short witnesses

**Small components.** For a component with at most three positions, retaining just one representative ensures that at most two change. For components of size at most two the same bound holds automatically. A roster witnessing avoidance at cost at most two suffices whenever $q_I\ge1$. With no marks the original roster already avoids the target. An avoidance witness of cost three requires at least two marks. A light witness must always have cost at most two.

[`short` and `twoMarks`](UniqueScreen.lean) enforce these tests. The proof of [`price_from_masks`](UniquePrices.lean) transports the bounds from masks to actual rows on arbitrary ground sets. Two extra states of the mixed path and one extra state of the A triangle appear in [the revised certificates](UniqueCases.lean). [The truncation checks](RadiusAudit.lean) remove these additions and verify that the respective earlier lists fail the new test with the displayed purchases. This is a check of these lists, with no assertion that the number of added states is optimal.

**Complete B components.** The original [column description](../formal-unique/UniqueColumns.lean) gives each position a fixed three-element base and distinct assigned columns from a set with one spare. Exchanging a position's column with the spare changes at most one more assignment. From the start, an arbitrary column can be made spare at cost at most one. To make $c$ spare and put $d\ne c$ at a chosen position, first make $d$ spare, then place it there, then make $c$ spare. The last step preserves the assignment of $d$. Thus every intermediate roster differs from the original in at most three positions. See [`Ready.prescribe`](UniqueExchange.lean).

For a target missed by all purchased bases, start with the original assignment. If it avoids the target we are done. Otherwise a contacting row uses a column belonging to the target. Free that column. An avoiding assignment here again suffices, by the cost-one bound. Otherwise there is a second target column in use. The two columns give two distinct marks and a light witness at cost at most one. Only after these two marks have been established do we need arbitrary prescribed assignments, each of cost at most three. They are within the allowance of $2q_I$ and determine the same request as before. See [the column tests](UniqueDemand.lean) and [the common-pair argument](UniqueCommon.lean).

## 5. Finding a local maximum

Start at any maximum packing. Check uniqueness at all packings within distance six. A failure gives a packing with a position admitting zero or at least two private replacements. Otherwise, if some packing in that ball has strictly larger contact count, move to it and repeat. If there is no such packing, the local criterion holds.

There are at most $\nu^2$ ordered pairs of positions, and each move increases the count by at least one. [`ascent_finishes`](RadiusSearch.lean) proves the stronger bound that the initial count plus the number of moves is at most $\nu^2$. The computation of the tests, given a starting maximum, requires only enumeration of bounded-size exchanges and checks of membership, intersections and cardinalities. Searching for the first maximum is outside this conclusion. A failed test gives no converse to the cover bound.

If every maximum packing has unique replacements, the failure branch is impossible. This implication is [`exact_local`](RadiusSearch.lean). In particular the [earlier sharp examples](../formal-unique/UniqueSharp.lean) are also sharp for the new condition. The [application](RadiusConsequence.lean) gives a partition of the input triple system or an explicit chain reaching a failed uniqueness test.

## 6. The new hypothesis is strictly weaker

Fix $m\ge7$ and use indices modulo $m$. Put $L_i=\{a_i,b_i\}$ with all $2m$ points distinct. Take the three rows per index

$$
U_i=L_i\cup\{a_{i-1},a_{i+1}\},\qquad
P_i=L_i\cup\{a_{i-1},b_{i+1}\},\qquad
X_i=L_i\cup L_{i+1}.
$$

Within each index all three rows touch. The only other contacts are between $X_i$ and $U_{i+1},P_{i+1}$. These facts follow from [the cycle geometry](CycleIndex.lean), [row incidence](CycleRows.lean) and [the contact characterization](CycleContacts.lean).

A packing has at most one row at each index. A choice of $U_i$ or $P_i$ independently at every index gives a packing of size $m$. In a packing of that size, any $X_i$ forces $X_{i+1}$, so the only other possibility is all $m$ connectors. This is [the classification](CyclePacking.lean). The $m$ triples $L_i\cup\{a_{i-1}\}$ cover every row and the packing gives the matching lower bound.

In a packing of alternatives, the unchosen alternative at each index is its unique private replacement. Connectors have two owners. The private alternatives at distinct indices do not touch, so the ordered contact count is $m$. The all-connector packing lies at distance $m$, and each unused alternative has two owners there. Thus it has no private replacement at any position. See [the exact lists](CyclePrivate.lean).

Finally, the displayed family consists of **all tetrahedra of its triple shadow**. A pair of points in columns $i-1,i+1$ occurs together in at most one displayed row. If a tetrahedron contains such a pair, every triple through that pair belongs to that row, which determines the tetrahedron. Otherwise all occupied columns are equal or consecutive, because every pair of its vertices belongs to a displayed row. The tetrahedron must consist of two full consecutive columns. See [the induced family proof](CycleTetra.lean) and [the complete separation statement](CycleSeparation.lean).

This proves strictness even if one tests every distance less than the packing size. It does not show that six is the smallest radius sufficient for the cover bound.
