# Guide to the proof

The two public statements are at the end of [Statements.lean](Statements.lean). This guide follows the proof dependencies and indicates where the argument differs from [the article](../paper.tex). In the Lean sources `PrivateCover.Full` is the main namespace. The finite checker uses `Full.Finite` and the rank-three calculation uses `Full.Three`.

## From the hypotheses to the two endpoints

- [Section 1](../paper.tex#L54-L145) uses a private replacement outside the current packing. In [`replacement` and `passes`](Statements.lean#L19-L30) the second replacement is tested in the updated packing. Both steps may act at the same position. There is no search over arbitrary simultaneous exchanges.
- In [`triples`](Statements.lean#L31-L49) a connected triple has a centre with two incident edges. Quantifying over ordered distinct positions catches every possible centre, including triangles. A link needs just one touching pair of private rows. The single can be at any of the three positions. [`induced_eq`](Statements.lean#L53-L60) identifies the tested family with the rows avoiding all outside representatives.
- [Freeze.lean](Freeze.lean) removes $D$. The lemmas `private_after`, `single_after` and `link_after` preserve the original lists and the corresponding graph. `family_after` proves the exact equality of the tested families. The ten earlier modules in [formal-local](../formal-local/) include [`maximum_remaining` and `tested_remaining`](../formal-local/StarRestriction.lean).
- [`Frame`](Frame.lean) is the problem with no exceptions. [PrivateSteps.lean](PrivateSteps.lean) derives such a frame directly from the global hypothesis or after freezing the exceptions. Buying all $k$ faces at each exceptional position costs one extra per position. The empty-family case removes the auxiliary inhabited-type assumption used to name points.

## Sections 2–4, from lists to simultaneous choices

The owner $u$ of an unpaid target $t$ differs from it in one point. Its hole is the point of $t$ missing from $u$. Its outside point is the unique member of $u$ outside $t$. [Moves.lean](Moves.lean), [Pairs.lean](Pairs.lean) and [Crossing.lean](Crossing.lean) derive the swap rule from these sets and maximum packing. The two orientations of a contact are encoded by [`Duel`](Duels.lean). [`Scope`](Support.lean) records membership in the induced family on named positions. It is checked against every outside representative.

The local replacement arguments in [Gains.lean](Gains.lean), [Grid.lean](Grid.lean), [Variable.lean](Variable.lean), [Secondary.lean](Secondary.lean) and [Restrictions.lean](Restrictions.lean) use positive packings after the actual changes. They yield the restrictions on choices and [the exceptional requests](Special.lean). No test on an isolated pair is required.

[RichData.lean](RichData.lean) specifies what a purchase at a rich position must achieve, including a face of the representative itself. [LargeLists.lean](LargeLists.lean) handles arbitrarily long lists. [Envelopes.lean](Envelopes.lean), [Partners.lean](Partners.lean), [Recipients.lean](Recipients.lean) and [Donors.lean](Donors.lean) prove the transfers for double books. [`Frame.rich_cover`](RichCover.lean) combines the full-price, discounted and ordinary positions. Its conclusion bounds the union of purchases and supplies the choices needed at any still unpaid target. It also supplies the marked-face conditions used below for $k=3$.

### A Hall argument for the choice step

Here the proof uses an alternative to the orientation argument of [Section 4](../paper.tex#L431-L617).

1. [Encoding.lean](Encoding.lean) associates to an option a three-letter set. Its letters are the owner's hole, the point removed by the private step, and an encoded tip. If that tip is another owner's outside point, the code uses that owner's hole instead. The code is injective on the relevant outside points. [Admission.lean](Admission.lean) establishes all the abstract [routing rules](RoutingData.lean) from the geometric hypotheses.
2. Apply Hall to the lists of codes whenever possible. Otherwise take a minimal deficient family $I$. If $V$ is the union of its lists, $|I|=|V|+1$. [RoutingLinks.lean](RoutingLinks.lean) and [RoutingGrowth.lean](RoutingGrowth.lean) show that the words can grow from any root with at most one new letter per added word. The full alphabet has size at most $|V|+2$. Distinct owner tags occupy $|I|$ letters.
3. [RoutingClosed.lean](RoutingClosed.lean) shows that the words of this family cannot occur at a remaining owner. Suppose no two owners sharing a word can use it together. The triangle rule then bounds the incidences at each word by two. [RoutingPaint.lean](RoutingPaint.lean) propagates the colour of the possible untagged letter and bounds the number of singleton lists by one. The total incidence count would be at least $2|I|-1$ and at most $2|V|$, a contradiction.
4. [RoutingRepair.lean](RoutingRepair.lean) deletes two compatible owners together with their shared word and proves Hall's inequalities for the remaining lists inside this family. [RoutingCount.lean](RoutingCount.lean) and [RoutingChoice.lean](RoutingChoice.lean) complete the induction. [`Frame.selection`](Selection.lean) and [`Running.choose`](Pending.lean) apply it to the original rows. Once special requests and A requests are put aside, only paired single B requests can still clash.

## Sections 5–6, what the finite certificates prove

The certificates use an arbitrary common set of unnamed points and injectively named varying points. [Masks.lean](Masks.lean), [Chart.lean](Chart.lean) and [ChartMove.lean](ChartMove.lean) prove the meaning of the bit operations, distance tests and single changes. [Overlay.lean](Overlay.lean) and [Roles.lean](Roles.lean) cover every permitted identification of point names between two groups. Thus the enumeration needs no assumption on the size of the ground set.

[`Board` and `Base`](Board.lean) distinguish original lists from extra rows known only on specified scopes. [BoardChecks.lean](BoardChecks.lean) checks compatibility with actual private lists. [CompletePool.lean](CompletePool.lean), [BoardMoves.lean](BoardMoves.lean), [Branch.lean](Branch.lean) and [Obstruction.lean](Obstruction.lean) justify the possible gains after changes and the augmentations. [`Base.sound`](Certificate.lean) proves by induction that an accepted certificate yields the indicated disjunction of known rows. A split must cover every possible gain. A packing leaf must actually exceed the permitted size. A row leaf must establish one of the proposed outcomes. The depth limit only cuts off acceptance.

| Enumeration | Inputs | Kernel checks |
|---|---|---|
| A/A, A/B, B/B | 14, 9, 14 | [RayTables.lean](RayTables.lean), [RayCheck.lean](RayCheck.lean) |
| Book/A, book/B, top/A, top/B | 28, 39, 39, 28 | [SealTests.lean](SealTests.lean), [SealCheck.lean](SealCheck.lean) |
| Book/book, book/top, top/book, top/top | 238, 169, 169, 238 | [SealCheck.lean](SealCheck.lean) |

These are 985 indexed inputs including direct identities and impossible cases. The lists of proof trees are explicit Lean data. Their checks use `decide +kernel`. The mathematical uses are in [RayPair.lean](RayPair.lean), [Mixed.lean](Mixed.lean), [SealSound.lean](SealSound.lean) and [Designated.lean](Designated.lean). Only the consequences needed for these covering statements are required. No correctness assumption about a tree generator or the earlier finite checks enters the theorems.

## Sections 7–8, simultaneous exchanges for ranks at least five

[WidePayment.lean](WidePayment.lean) assigns directions at singles and pays all A requests. An unpaid target would have only B clashes at endpoints with more than $k-3$ B directions. [Matching.lean](Matching.lean) bounds the number of paired ends and unpaired owners by $k$. [Witness.lean](Witness.lean), [Obstacle.lean](Obstacle.lean) and [Availability.lean](Availability.lean) charge blocked directions to distinct unpaired owners. This already rules out a sole pair.

[Raids.lean](Raids.lean) states exactly when the exchanges for different pairs combine to contradict maximum packing. [CrossPair.lean](CrossPair.lean) and [Coordination.lean](Coordination.lean) prove the necessary avoidance statements. Two counting shortcuts replace parts of the written coordination argument.

- With two pairs, choose a first endpoint whose outside point differs from the opposite tip. At least one end of the second pair has two free directions, so a specified hole of the first pair can be avoided. [TwoPairs.lean](TwoPairs.lean) uses that fact to settle reciprocal choices. This step uses $k\ge5$.
- With $s\ge3$ pairs, give each pair one possible successor, using a directed triangle and sending all remaining pairs to its first vertex. No pair is the successor of its successor. At least $2s-3$ free directions are available. At most $2(s-2)$ are forbidden by holes outside the pair and its successor. [ManyPairs.lean](ManyPairs.lean) chooses directions this way and proves `Frame.high_cover`.

## Section 10, pairs covering triples

[ThreeLines.lean](ThreeLines.lean) gives the exact A and B forms. The B line uses $a,b,d,e,l,m$ for the paper's $a,b,d,e,u,t$. [ThreeFixed.lean](ThreeFixed.lean) fixes the rich purchases and each single's base. [ThreeSpecial.lean](ThreeSpecial.lean) proves that a designated single can always be activated. The potential donating book would have to be that single. [ThreeSeats.lean](ThreeSeats.lean) identifies the other owner of an unpaid internal row.

| Part of Section 10 | Evidence |
|---|---|
| Forced alternatives and constrained endpoints | [ThreeExtra](ThreeExtra.lean), [ThreeRemote](ThreeRemote.lean), [ThreeMapped](ThreeMapped.lean), [ThreeMixed](ThreeMixed.lean), [ThreeConstrained](ThreeConstrained.lean) |
| Isolated two-vertex component | [ThreeCorner](ThreeCorner.lean), [ThreeContact](ThreeContact.lean), [ThreeForce](ThreeForce.lean), [ThreeClosed](ThreeClosed.lean) |
| Opposite requests and marked pairs | [ThreeOpposed](ThreeOpposed.lean), [ThreeAlign](ThreeAlign.lean), [ThreeMark](ThreeMark.lean), [ThreeMarked](ThreeMarked.lean) |
| Final assignment and budget | [ThreeIncidence](ThreeIncidence.lean), [ThreeAssignment](ThreeAssignment.lean), [ThreeLedger](ThreeLedger.lean), [ThreeCover](ThreeCover.lean) |

The isolated component is handled by determining the available rows at the three outside positions and invoking Mixed I there. [ThreeAugment.lean](ThreeAugment.lean) checks the cardinality argument for all four-, five- and six-row augmentations using the actual scopes. In particular, `Knot.reject` exhibits six mutually avoiding rows on at most five positions.

For the final choices the difficult pending incidences form a matching on the original endpoints. Any $s$ of them use $2s$ endpoints, hence at least $s$ A pairs. Hall assigns each incidence to a different A pair, including when two incidences connect the same A pairs. The remaining cases can be filled independently. [`Policy.default`](ThreeAssignment.lean) leaves a default pair at every A pair that needs one. If both endpoints of a pending B request are constrained outside A pairs, an inactive endpoint of its associated A pair duplicates one of their defaults. Redirect that purchase to the pending request. [`Need.exclusive`](ThreeClosed.lean) proves there is no competing request at that position. This realizes the pooled budget with one further purchase per single, even for several requests associated with the same marked pair.

Finally [`Policy.complete`](ThreeCover.lean) checks coverage row by row. [`Three.cover`](ThreeCover.lean) combines that proof with the family of purchased pairs and its cardinality bound.
