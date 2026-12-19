# Square exchanges in products of packings

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [TeX source](paper.tex) · [Checks](checks/) · [Article index](../../README.md)

## Result

Let $\mathcal F$ be a finite family of four-sets, $\nu$ the maximum size of a packing with no repeated triple, and $\tau$ the least number of triples covering the family. Write $m=\nu(\mathcal F)$. A product has $m$ positions. At each position take a single member or two distinct members sharing a triple. Members at different positions must avoid sharing a triple. Choose the largest possible number of paired positions.

The singles form a maximum packing of the subfamily $X$ avoiding all paired ends. A private square changes two singles $U,W$ simultaneously. Both new members lie in $X$, avoid each other and have precisely $U,W$ as owners. Its base is $U\cap W$, of size two. At each single draw the bases as edges on its four points, with one edge for each distinct partner.

**Theorem 1** gives

$$
\tau(\mathcal F)\le 3m+h-g+\tau(\mathcal E).
$$

- $h$ counts singles whose bases form a matching, including the empty matching.
- $g$ counts singles with at least three partners on one base.
- $\mathcal E$ has at most one exception from each single whose bases are two adjacent distinct edges. If these edges meet at $x$, the two partners have a unique common point $y$ outside $U$. Include $U-x+y$ if it belongs to $\mathcal F$.

One can subtract the number of odd-order paths, including isolates, in the residual graph of Section 10, and pay only for exceptions still missed. Proposition 6 gives further restrictions on the exceptions.

In particular $\tau\le3\nu$ when at every single there are two partners on one base, a three-edge star or a triangle. This proves corresponding cases of [Erdős Problem 719](https://users.renyi.hu/~p_erdos/1981-16.pdf#page=8). Section 12 gives tetrahedron families with unbounded packing number on which every row in the displayed packing has exactly two partners on one base. Another example realizes a nonempty residual graph.

The proof combines [Products of maximum packings of four-sets](https://github.com/Javilop/erdos-719-packing-products/blob/e73bb213d301d9bbc980db3cf5cbfb0d7bee8942/paper.pdf) and [Private squares in packing and covering](https://github.com/Javilop/erdos-719/blob/f36b631d433a1bae0d7265d34756a7a2cb063ee9/supplements/private-squares/paper.pdf). Maximizing the number of paired positions restricts the possible bases at a single. Contacts across the positions are treated by switching squares, constructing products with more pairs and paying on paths and even cycles.

## Verification

Run the following command from this directory. The regular check needs Bash, Python 3.9 or later and `diff`. It uses no external Python packages, network access or Lean installation.

```sh
bash verify.sh
```

The script compares the result with [the recorded output](checks/expected.txt). The common repository check validates [SHA256SUMS](SHA256SUMS) before running each article's script. To check the files separately on a system with GNU coreutils, use `sha256sum -c SHA256SUMS`.

[cover.py](checks/cover.py) constructs a cover from `construct(family, singles, pairs)`. Supply the family and singles as sets of frozensets of integers, and the pairs as a list of pairs of such frozensets. The caller must supply a product satisfying both optimality assumptions. The code checks the product conditions, the owner sets in $X$, Proposition 6, the residual graph and the output cover. At a paired position it chooses a fixed admissible prescription. It greedily covers the remaining exceptions, charging the number of triples actually used for these exceptions. The proof permits an optimal cover of the exceptions.

### Local tests

The checks use four-sets and literal intersections. Their counts refer to the normalizations below. Local tests impose the listed packing, owner and tip conditions. They do not require the profiles to be realizable in a globally optimal product.

- [menus.py](checks/menus.py) fixes the target $\{0,1,2,3\}$, two owner holes $0,1$ and outside points $4,5$. At each owner there are three choices of a repeated held point or three choices of distinct held points in increasing order. The first case uses four distinct tips. The second uses three distinct tips since the cross deletions agree in tip by Lemma 3. A tip may equal the other owner's outside point. Further points are named by first appearance. There are 21,312 full profiles, of which 9,107 pass the joint tests. The program checks the matching property, the restriction on reciprocal contacts and Lemma 5. There are 72 perfect matchings.
- [upgrades.py](checks/upgrades.py) keeps the same target and owners for Section 9. Hole 2 belongs to the paired end and 3 is free. At each owner the discarded choice has the owner's hole as tip at deletion 3. The other tips obey the same conditions as above. Of 1,288 profiles, 310 pass the joint tests. Five give the product change of Section 9, including two using distinct bases at a row. One gives the residual conflict and its slot formula. The old pair uses fresh outside points. The proof only needs its opposite end to avoid the target and the moves.
- For Section 8, the program instead uses three singles and two colours, with incompatible choices at equal colours. The common tip on each edge in each colour is given by rule I. All six tips are distinct because every two edges share a vertex. On an edge the two tips may include the third owner's outside point in either colour or in neither. All remaining tips are fresh. This gives 27 profiles. Three pass the tests, one with distinct partners and two with a common partner in one colour. Each new product is checked directly by counting positions and testing intersections.

### Examples and controls

[examples.py](checks/examples.py) optimizes products by a deletion and selection recurrence. It constructs and checks one optimal product and its cover for each of the 32,768 subfamilies on six points. It checks all local types, path exceptions with two path rows and three requests at one paired end. Changing one of the outside points in the latter example improves its product, as predicted by Proposition 6.

Both examples of Section 12 are reconstructed from their triple shadows. The first uses five core points and gives 90 tetrahedra, 30 singles and 60 purchases. The second gives 22 tetrahedra, maximum packing size seven, maximum pair count one and 17 purchases.

[negative.py](checks/negative.py) uses the two-colour obstruction from Section 6 of the earlier private-square article. Its displayed nine singles form a maximum packing, with no private replacement at that packing. Their initial purchases leave one three-owner target. The optimum product has two pairs. The checks also reject six malformed or insufficient inputs.

### Lean 4

[Menus.lean](checks/Menus.lean) proves three normalized implications. With Lean 4.34.1 installed, run

```sh
CHECK_LEAN=1 bash verify.sh
```

All three `#print axioms` commands report [no axioms](checks/lean-expected.txt). The default prelude suffices.

- `perfect_linked` gives the implication of Lemma 5. The owner hole and its outside point use the same symbol. The inputs describe two choices at each owner. Distinct choices on one base have disjoint tip sets. On different bases the crossed deletion carries a common tip. A forbidden pair has a rule I contact or a reciprocal contact with mutually held holes, by Lemma 4. In the latter case packing excludes a third common outside symbol in the two partners.
- `short_triangle` excludes simultaneous pairwise conflicts of the three single surviving choices at the end of Section 6, given their possible held points and the necessary conflict condition.
- `no_odd_cycle` proves the parity calculation in Section 10 for alternating binary edge labels.

The reduction to these hypotheses and the other steps of the general proof are given in the article. The finite Python tests are separate from these symbolic checks.

## Rebuilding the PDF

Use a TeX installation with pdfLaTeX, MathPazo, Latin Modern, TikZ and the packages listed in the preamble. Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in a separate build directory containing a copy of the source. Keep auxiliary files outside this directory so the manifest remains exact.

## Attribution and licensing

Javi Lopez directed this research and used OpenAI Codex (GPT-6) extensively in developing and checking the mathematical arguments, preparing the manuscript and writing the verification code.

The article and explanatory text are available under [CC BY 4.0](LICENSE-article.md). The original verification code is available under the [MIT licence](LICENSE).
