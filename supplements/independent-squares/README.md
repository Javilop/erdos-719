# Independent squares in packing and covering

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [TeX source](paper.tex) · [Checks](checks/) · [Article index](../../README.md)

## Result

Let $\mathcal F$ be a finite family of four-sets, $\nu$ its maximum packing size and $\tau$ its covering number, using triples both for contacts and for covering. A product has $m$ positions. At each position take a single member or a pair of distinct members sharing a triple. Members at different positions must avoid sharing a triple.

In a square with core $pq$ and rim $a,b,c,d$, the two options are $\{pqab,pqcd\}$ and $\{pqbc,pqda\}$. Group some single positions in twos, each giving one option of a square whose other option also belongs to the family. Require all members offered in different groups to avoid each other, treating every remaining single and paired position as its own group. Write $h$ for the number of ungrouped singles.

**Theorem 1.** From these data one can produce in polynomial time a packing of size $m+1$, a product of the same size $m$ with more paired positions, or a triple cover of size at most $3m+h$. A new product can change the groupings or lose them.

In particular, choose a product with $m=\nu$ and the largest number of paired positions among all products of that size. If every single is grouped, then $\tau\le 3\nu$. This proves corresponding cases of [Erdős Problem 719](https://users.renyi.hu/~p_erdos/1981-16.pdf#page=8).

Only one square partner per grouped single is needed. The alternative makes no assumptions on contacts of the other members of the family with the groups. Section 8 compares [Matching domains](https://github.com/Javilop/erdos-719-matching-domains/blob/72b103b0295c77f5f6db0e1fc8a272d706b299f7/paper.pdf), [Simultaneous savings on cycles](https://github.com/Javilop/erdos-719-cycle-savings/blob/eb7a2f644fa45eabe186758b8d8af6de4bb7f09c/paper.pdf) and [Square exchanges in products](https://github.com/Javilop/erdos-719/blob/f9669435a6fc198806d3420b3a933464583536e9/supplements/square-products/paper.pdf) on one product. The example is an arbitrary family of four-sets. The comparison concerns the stated data and makes no claim about other representations of the family.

**Theorem 2.** In an optimum product as above, a leftover row may also have a list of two or three square changes on a common base. The partners in its list must be distinct leftover rows. The moves of each change must touch exactly its two owners among the leftover rows and avoid all paired ends and all offered members of all square groups. The lists may interfere with one another. If $b$ leftover rows have no list and $g$ have three changes each, then $\tau\le 3\nu+b-g$. In particular $b\le g$ suffices for the factor three.

Section 19 gives a connected family of 129 four-sets with 37 positions and six paired positions at optimum. The new combined criterion gives 111. The example includes a five-cycle of incompatible lists. The comparisons are about the bounds obtained on the stated product, independently of other possible covers.

## Using the constructive alternative of Theorem 1

In [alternative.py](checks/alternative.py) call `alternative(family, singles, pairs, domains)`. Supply each member as a frozenset of four points. Use comparable point names, for instance integers throughout.

- `family` and `singles` are sets of members. The second contains only the ungrouped singles.
- `pairs` is a list of pairs of members.
- `domains` is a list of triples of disjoint two-element frozensets. In order they give the core and the two pairs of opposite rim points.

The first component of the result is `"packing"`, `"product"` or `"cover"`. The second is the witness, respectively a set of members, a tuple of all new singles and paired positions, or a set of triples. The code checks the witness by direct inclusion and intersection tests. To obtain the cover directly for data satisfying both optimality assumptions, [cover.py](checks/cover.py) provides `construct` with the same arguments. It also returns the budget and counts for the intermediate steps.

## Verification

Run the following command from this directory. The regular check needs Bash, Python 3.10 or later and `diff`. It uses no external Python packages, network access or Lean installation.

```sh
bash verify.sh
```

The script compares with [the recorded output](checks/expected.txt). The common repository check validates [SHA256SUMS](SHA256SUMS). To check the files separately on a system with GNU coreutils, use `sha256sum -c SHA256SUMS`.

### Local tests

[geometry.py](checks/geometry.py) verifies the double coordinates, the helper table and the priority overlap. Each helper member uses a triple of the corresponding local member. Two fresh symbols therefore suffice for the two additions. The counts in the output distinguish their names.

[exposed.py](checks/exposed.py) tests two exposed labels $012,013$ in the same end $0123$. Use the coordinates $a,b,c,p,q,d,z,e$ of Section 6 for each request. Fix $0$ before $1$ in the first ordering of $a,b,c$ by symmetry. Its points $p,q,d,z$ are fresh and $e$ is fresh or $3$. In the second ordering use all permutations of $0,1,3$. Its $p,q,d,z$ may coincide with previously introduced points outside the paired end or be new in first-appearance order. The point $e$ may also be $2$. Of 49,626 patterns, the 5,618 with independent groups all have four distinct squares. In every case the code finds the two new paired positions. The opposite end is represented by $123$ and a fresh point. The proof uses only that this end avoids the groups and the two local members.

[profiles.py](checks/profiles.py) encodes the two colours at each slot by the bits of a two-bit mask. It ranges over all local profiles without two opposing neighbours, all compatible double profiles satisfying slot and opposite-slot uniqueness, and every subset of doubles assigned to this square. It tests the conditions of Section 7 on the 5,241 admissible profiles and constructs covers for all 121 permitted final profiles, with costs $0,1,2$ occurring $1,24,96$ times. A four-member control without the restrictions needs three faces.

### Products and controls

[examples.py](checks/examples.py) maximizes position count and then pair count by the recurrence of Section 20. The 42-member example has optimum $(11,3)$ and the constructed cover costs 31. The program also checks a 21-member example with a priority and examples using each type of near assignment. Three controls test rejection of a private local, an unblocked member and a contact across offered groups by the direct cover routine.

[families.py](checks/families.py) runs the full alternative. The counts below are in the order packing, improved product, cover.

- All 2,048 families on six points containing one fixed square give 1,024 packings, 1,020 improved products and 4 covers.
- Start with the two squares of Section 4 and their double. At each of the 14 other sides take the alphabetically first face missing from the offered rows. For each distinct such face $H$, add one paired position with ends $H+x$ and $(H-\min H)+x+y$ on two fresh points. This gives nine pairs. Varying all 14 sides gives 16,384 families, with 15,600 packings and 784 covers.
- Two requests at different labels of one paired end give a product improvement from $(9,1)$ to the optimum $(9,2)$.

### Checks for Theorem 2

- [menus.py](checks/menus.py) tests the two-list lemma on all 1,441,729 partial injections between ordered lists of eight points. The first two points give the base, the next two the complementary pair, and the final two pairs give the tips in order of the retained point. Direct partners are treated separately in the proof. Of the 384,937 remaining legal identifications, exactly 160 lack compatible changes. The test verifies both the description of those contacts and the four faces that exclude competing groups.
- [assignment.py](checks/assignment.py) tests the near and far opponents at both ends of a double, including exposure, mixed edges and each possible contact with a leftover. It requires the helper table only when a contact is absent or the contact faces are disjoint. Of 784 initial profiles, 129 pass these tests. After the prescribed purchases there are 592 residual cases, with 461 free assignments and 131 assignments to a single near opponent.
- [hybrid.py](checks/hybrid.py) verifies the five-cycle, every marked change, the optima of the constituent families, the two identifications and a 92-face cover by inclusion. Section 19 proves additivity of the two optima in this example. The example uses its separate covers to give a sharper count than the general bound.

### Lean 4

[Slots.lean](checks/Slots.lean) checks three local arguments. With Lean 4.34.1 installed, run

```sh
CHECK_LEAN=1 bash verify.sh
```

The default prelude suffices. The file records [the axioms](checks/lean-expected.txt) used by the kernel proofs.

- `exclusive_priority` proves that two prescriptions on two of three faces each cannot require opposite core and rim roles.
- `no_obstruction` excludes two opposing neighbours given the local, double and assignment constraints.
- `two_faces` tests all 256 words of four slots. For a permitted word, count members of each colour and pair them within their colours. When both counts are odd and both colours occur at one slot, first cover that slot together. The theorem proves that the cost is at most two.

The translation to these inputs and the remainder of the proof are written arguments in the article. The general proofs are independent of the finite checks.

## Rebuilding the PDF

Use a TeX installation with pdfLaTeX, MathPazo, Latin Modern, TikZ and the packages listed in the preamble. Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in a separate build directory containing a copy of the source. Keep auxiliary files outside this directory so the manifest remains exact.

## Attribution and licensing

Javi Lopez directed this research and used OpenAI Codex (GPT-6) extensively in developing and checking the mathematical arguments, preparing the manuscript and writing the verification code.

The original code is available under the [MIT licence](LICENSE) and the article and accompanying text under [CC BY 4.0](LICENSE-article.md).
