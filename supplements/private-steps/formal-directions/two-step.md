# The local label condition for unequal tips

For a Lean proof from the set definitions, see [StarSwaps](../formal-local/StarSwaps.lean) and [the transfer back to the full family](../formal-local/StarRestriction.lean). The [supplement](../formal-local/) also explains the resulting covering bounds and their hypotheses.

This handwritten argument checks the condition used by typeA in the [formal proof](PrivateDirections.lean). It gives a direct verification for one of the excluded configurations in the table of Section 5.

Fix k ≥ 4. Consider three single positions in the original maximum packing, one at the centre and two neighbours. Their sole private rows touch the central private row at the two indicated edges. Assume the three positions satisfy the local two-step hypothesis of the [article](../paper.pdf). Freeze the remaining packed rows and restrict attention to rows avoiding those frozen rows.

At either contact, swapping in a private row destroys the other position's sole private choice. Positivity after the step supplies a replacement at that other position. It must originally have touched both representatives since otherwise it was private there and was lost in the swap. Thus the original two representatives share exactly k−2 points. This reasoning can be applied on the pair by leaving the third representative unchanged.

Write the central representative as H+d and its private row as H+e, where H has k−1 points. A neighbouring private row must have form H−h+e+c. Indeed, it touches H+e and avoids H+d. The neighbouring representative arises by deleting the neighbour’s added tip and inserting a point outside the central private row, since the central private row avoids this representative. When the added tips differ, the deletion removes some f in H−h, and the insertion must restore d to give intersection size k−2. This is the A line of Section 5.

Suppose two A neighbours have the same f. Their h values are distinct, since otherwise the two representatives would touch. The same applies to their c values. Remove the k−4 central points remaining after the three points f and the two h values are removed from H. Name f by 0, the h values by 2 and 1, the points d,e by 3,4, and the c values by 5,6. The reduced data are

| Position | Representative | Sole private row |
|---|---|---|
| Centre | 0123 | 0124 |
| First | 1345 | 0145 |
| Second | 2346 | 0246 |

Every further row must have at least two owners by maximality and the complete private lists. For any two owners the row contains their intersection, including every point removed in the reduction. It takes one point from each of their two differences. This leaves ten possible additional rows. Discard 1346 and 3456, since either would extend 0123,0145,0246 to a packing of four rows.

For the remaining candidates the following are all possible extensions of the stated pairs to packings of size three. The lists are upper bounds since a candidate can be absent.

| Fixed pair | Possible extensions | Consequence |
|---|---|---|
| 2346,0145 | 0123,1235 | Swapping 1345 for 0145 forces 1235. |
| 0124,1235 | 2346,0236 | Swapping 0123 for 0124, then 1345 for 1235, forces 0236. |
| 1345,0236 | 0124 | Swapping 0123 for 0124, then 2346 for 0236, leaves 0124 empty. |

The last line contradicts the local hypothesis. This proves local distinctness on unequal-tip contacts. In particular, if every position is single, all contacts have unequal tips and k ≥ 5, then typeA and byOrientation supply the required cover. The example keeping just the six initial rows and 1235,1236 passes the one-step tests. The second step is essential for this local argument. The script [two_step.py](two_step.py) checks the lists and this last example.
