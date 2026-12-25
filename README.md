# Erdős #719 · Papers and proofs

Javi Lopez

[Problem statement](https://www.erdosproblems.com/719) · [Verification runs](https://github.com/Javilop/erdos-719/actions) · [File digests](papers.json)

For an r-uniform hypergraph with h edges, let m be the maximum number of complete (r+1)-vertex subhypergraphs with no shared edge. Each such subhypergraph saves r parts in a decomposition into single edges and complete (r+1)-vertex subhypergraphs. The Erdős–Sauer problem asks whether h − rm is at most the extremal number for avoiding that complete hypergraph.

This collection records partial results. The cited revisions specify the hypotheses, dependencies, proofs and scope of each computation. The results overlap. The number of articles is not a count of independent cases of the conjecture.

## Reading guide

For all orders in sufficiently large ranks, see [Paired exchanges](https://github.com/Javilop/erdos-719-paired-exchanges). For the rank-three result on up to 27 vertices, see [Persistence of active points](https://github.com/Javilop/erdos-719-active-points). For the covering argument through packing number 29, see [Tight families](https://github.com/Javilop/erdos-719-tight-families).

## Articles in this repository

Each article directory under `supplements/` contains the PDF, source, a description of its scope and a verification script. The article's own README distinguishes written arguments from finite checks and Lean proofs.

- [Persistence after deletion at any active point](supplements/persistence/paper.pdf) · [Proof and checks](supplements/persistence/) · Strengthens [the original persistence theorem](https://github.com/Javilop/erdos-719-active-points/blob/85f60db9339614b4ae4e3e0ee00d597688df08da/paper.pdf) for every choice of the deletion point and every packing in its link.
- [Private squares in packing and covering](supplements/private-squares/paper.pdf) · [Proof and checks](supplements/private-squares/) · Extends [the private replacement criterion](https://github.com/Javilop/erdos-719-two-replacements/blob/bd968a4027e6eaf0fdfc36650d9ea9bd08bc06fa/paper.pdf) to simultaneous exchanges of one or two rows. In four-sets, three square partners on a common pair reduce the charge at a row to at most two triples.
- [Removing complete five-point blocks in tetrahedron packings](supplements/induced-blocks/paper.pdf) · [Proof and checks](supplements/induced-blocks/) · Applies the [two-replacement criterion](https://github.com/Javilop/erdos-719-two-replacements) after block removal, even when the remaining packing falls short of a maximum.
- [Lifting local exchanges through books of four-sets](supplements/book-lifts/paper.pdf) · [Proof and checks](supplements/book-lifts/) · Extends [the two-insertion test](https://github.com/Javilop/erdos-719-double-insertions/blob/89e4542b140fca96346bfa374503385f85418517/paper.pdf) to multiple books per component and gives a covering criterion for successive rounds of removal.
- [Expansion and reciprocal contacts in products of four-sets](supplements/single-positions/paper.pdf) · [Proof and checks](supplements/single-positions/) · Improves [the representative condition](https://github.com/Javilop/erdos-719-representatives/blob/f379fbeb2433a459df1ae091fd00ac8e3a438429/paper.pdf) from 3s points to 5s/2 for every s singleton positions and gives an assignment test for reciprocal contacts.
- [A multiplicity balance for covers of four-sets](supplements/multiplicity-balance/paper.pdf) · [Proof and checks](supplements/multiplicity-balance/) · A degree-four criterion under a five-point condition and a packing inequality for arbitrary degrees. Related to [Four incidences on lightly marked rows](https://github.com/Javilop/erdos-719-four-incidences) and [Single private replacements](https://github.com/Javilop/erdos-719-single-replacements).
- [Square exchanges in products of packings](supplements/square-products/paper.pdf) · [Proof and checks](supplements/square-products/) · For [products](https://github.com/Javilop/erdos-719-packing-products) with as many paired positions as possible, two [square partners](supplements/private-squares/paper.pdf) on a common base at each single suffice for the factor three.
- [A density bound for arbitrary families of triples](supplements/sparse-shadows/paper.pdf) · [Proof and checks](supplements/sparse-shadows/) · Extends [the forward-link argument](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/paper.pdf) to links with pair shadow of maximum average degree at most 141/20, allowing unbounded packing size and pair multiplicity.
- [Independent squares in packing and covering](supplements/independent-squares/paper.pdf) · [Proof and checks](supplements/independent-squares/) · For square groups in an optimum product, removes the separation condition of [Matching domains](https://github.com/Javilop/erdos-719-matching-domains/blob/72b103b0295c77f5f6db0e1fc8a272d706b299f7/paper.pdf) and permits additional [square changes](supplements/square-products/paper.pdf) at the remaining singles.
- [Forest covers of triples and four-sets](supplements/forest-covers/paper.pdf) · [Proof and checks](supplements/forest-covers/) · Extends the [expansion tests](supplements/single-positions/paper.pdf) for a maximum packing of four-sets. Join rows sharing two points. It suffices that each component of s rows uses at least 2s points.
- [Inserting missing faces in the Erdős–Sauer decomposition problem](supplements/hole-exchanges/paper.pdf) · [Proof and checks](supplements/hole-exchanges/) · Strengthens [the tree count in Section 28](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/paper.pdf) and gives an exact exchange rule at a fixed core in every rank.
- [A shadow bound and short contact cycles](supplements/contact-cycles/paper.pdf) · [Proof and checks](supplements/contact-cycles/) · Extends [the cycle method](https://github.com/Javilop/erdos-719-cycle-savings/blob/eb7a2f644fa45eabe186758b8d8af6de4bb7f09c/paper.pdf) to contact cycles of lengths 4, 6 and 8 without a fixed core. Under the local two-contact condition the factor three holds with up to three common members.
- [Two scales of exchange in simplex decompositions](supplements/binary-exchanges/paper.pdf) · [Proof and checks](supplements/binary-exchanges/) · For each fixed rank r ≥ 3, some families admit no nonidentity [one-star reduction](supplements/hole-exchanges/paper.pdf). A simultaneous exchange requires order nʳ deletions, while storing a packing brings the minimum down to order n². A stability bound allows new simplices.
- [Packing excess over a block system](supplements/four-extra/paper.pdf) · [Proof and checks](supplements/four-extra/) · Extends the [classification of tight four-set families](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/paper.pdf) to families with b prescribed blocks and packing number at most b+4, with no bound on b. Includes the decomposition bound in higher ranks under the same condition.
- [The Erdős–Sauer bound from rank 16,383](supplements/marked-pairs/paper.pdf) · [Proof and checks](supplements/marked-pairs/) · Gives τ ≤ (k − 1.004)ν for all k ≥ 16,384 and the decomposition bound at all orders for r ≥ 16,383. Extends [Paired exchanges](https://github.com/Javilop/erdos-719-paired-exchanges/blob/8bccbc341d5b0012c2649edd87640b1c4fff1fa3/paper.pdf).
- [Face covers with a polynomial size bound](supplements/polynomial-covers/paper.pdf) · [Proof and checks](supplements/polynomial-covers/) · Gives τ ≤ (k − 1.01)ν for k ≥ 4 when 92|ℱ| ≤ k³ν, larger explicit ranges through degree five and a saving proportional to kν at each fixed polynomial degree for sufficiently large k. Extends [A superpolynomial range](https://github.com/Javilop/erdos-719-superpolynomial/blob/d81dfe4d16cff337be7c097f8c4868942f368b73/paper.pdf).
- [Positive and unique private replacements in packings of four-sets](supplements/positive-radius/paper.pdf) · [Proof and checks](supplements/positive-radius/) · A radius-two condition gives τ ≤ 3ν. Exactly one private replacement at each position of every maximum packing gives the sharp bound 3τ ≤ 5ν, including for tetrahedra of triple systems. Section 9 compares [single replacements](https://github.com/Javilop/erdos-719-single-replacements) and [products](https://github.com/Javilop/erdos-719-packing-products).
- [Two private steps and covers in ranks at least three](supplements/private-steps/paper.pdf) · [Proof and checks](supplements/private-steps/) · [Lean proofs of Theorems 1 and 2 for k = 3 and k ≥ 5](supplements/private-steps/formal-closure/) · [Earlier local results](supplements/private-steps/formal-local/) · For every k ≥ 3 the factor k − 1 holds if all positions admit a private replacement initially and after any one or two such steps from some maximum packing. Theorem 2 tests only certain connected triples of positions. Section 12 compares [the four-set condition](supplements/positive-radius/paper.pdf) and [private squares](supplements/private-squares/paper.pdf).
- [One private step and face covers](supplements/one-step/paper.pdf) · [Proof and checks](supplements/one-step/) · For k = 3, 4 or k ≥ 15, one step suffices in the [two-step criterion](supplements/private-steps/paper.pdf). A positive maximum packing that remains positive after any single replacement gives τ ≤ (k−1)ν.
- [One private step and face covers from rank five](supplements/deterministic-step/paper.pdf) · [Proof and checks](supplements/deterministic-step/) · A deterministic proof for k ≥ 5 fills the range 5 to 14 in the [one-step criterion](supplements/one-step/paper.pdf). Together the two papers give τ ≤ (k−1)ν for every k ≥ 3 if a positive maximum packing remains positive after each single replacement.
- [Residual sampling for packings of four-sets](supplements/residual-sampling/paper.pdf) · [Proof and checks](supplements/residual-sampling/) · Self-contained proof of the residual estimate in [Sections 4–7](https://github.com/Javilop/erdos-719-rotational-design/blob/55c47fb2daec7b7f2e7dce58b46f50e9426c5649/paper.pdf), with direct checks of the five designs and all 74,326 profiles for the sampling tables at orders 23–27.

## Earlier articles by subject

The links below pin both the PDFs and the corresponding source trees to specific commits. These revision dates need not coincide with the first public appearance of the results.

### Decomposition bounds and higher ranks

| Paper | Source | PDF |
|---|---|---|
| Paired exchanges for the Erdős–Sauer problem | [`8bccbc34`](https://github.com/Javilop/erdos-719-paired-exchanges/tree/8bccbc341d5b0012c2649edd87640b1c4fff1fa3) | [PDF](https://github.com/Javilop/erdos-719-paired-exchanges/blob/8bccbc341d5b0012c2649edd87640b1c4fff1fa3/paper.pdf) |
| The Erdős–Sauer decomposition bound from rank 262143 | [`19b3dfb1`](https://github.com/Javilop/erdos-719-rank-threshold/tree/19b3dfb1ff53a7f78403f27b4c2edf8604507c76) | [PDF](https://github.com/Javilop/erdos-719-rank-threshold/blob/19b3dfb1ff53a7f78403f27b4c2edf8604507c76/paper.pdf) |
| The Erdős–Sauer decomposition problem in all sufficiently large ranks | [`126dbd6f`](https://github.com/Javilop/erdos-719-large-rank/tree/126dbd6f2eb681180f7837d8fc80ca2bd547385a) | [PDF](https://github.com/Javilop/erdos-719-large-rank/blob/126dbd6f2eb681180f7837d8fc80ca2bd547385a/paper.pdf) · [logarithm](https://github.com/Javilop/erdos-719-large-rank/blob/126dbd6f2eb681180f7837d8fc80ca2bd547385a/logarithm.pdf) |
| A superpolynomial range for the Erdős–Sauer decomposition problem | [`d81dfe4d`](https://github.com/Javilop/erdos-719-superpolynomial/tree/d81dfe4d16cff337be7c097f8c4868942f368b73) | [PDF](https://github.com/Javilop/erdos-719-superpolynomial/blob/d81dfe4d16cff337be7c097f8c4868942f368b73/paper.pdf) |
| A density bound for face covers and two applications to the Erdős–Sauer problem | [`edfa740b`](https://github.com/Javilop/erdos-719-quadratic/tree/edfa740b80674b381e32ccb5dd597b698dd766b7) | [PDF](https://github.com/Javilop/erdos-719-quadratic/blob/edfa740b80674b381e32ccb5dd597b698dd766b7/paper.pdf) |
| Pair covers of triples and triple covers of four-sets | [`6929656f`](https://github.com/Javilop/erdos-719-link-covers/tree/6929656f4423321bcf5b69bb7e81b2a28060f6a1) | [PDF](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/paper.pdf) · [eight](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/eight.pdf) · [nine](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.pdf) |

### Rank three by number of vertices

| Paper | Source | PDF |
|---|---|---|
| Persistence of active points in tetrahedron packings | [`85f60db9`](https://github.com/Javilop/erdos-719-active-points/tree/85f60db9339614b4ae4e3e0ee00d597688df08da) | [PDF](https://github.com/Javilop/erdos-719-active-points/blob/85f60db9339614b4ae4e3e0ee00d597688df08da/paper.pdf) |
| A neighbourhood potential for tetrahedron packings | [`0a849427`](https://github.com/Javilop/erdos-719-johnson-potential/tree/0a849427d29d18425df1b0ac68ebd485563cf8d2) | [PDF](https://github.com/Javilop/erdos-719-johnson-potential/blob/0a849427d29d18425df1b0ac68ebd485563cf8d2/paper.pdf) |
| Residual degrees in tetrahedron packings | [`55c47fb2`](https://github.com/Javilop/erdos-719-rotational-design/tree/55c47fb2daec7b7f2e7dce58b46f50e9426c5649) | [PDF](https://github.com/Javilop/erdos-719-rotational-design/blob/55c47fb2daec7b7f2e7dce58b46f50e9426c5649/paper.pdf) |
| Local squares and tetrahedron packings | [`ae903cc0`](https://github.com/Javilop/erdos-719-local-squares/tree/ae903cc0c1006bc786fc98ef393266d6b2e6dfc5) | [PDF](https://github.com/Javilop/erdos-719-local-squares/blob/ae903cc0c1006bc786fc98ef393266d6b2e6dfc5/paper.pdf) |
| Ten triples after deletion and twenty-one four-sets | [`d1c9acaa`](https://github.com/Javilop/erdos-719-twenty-one/tree/d1c9acaa57a057d07856ca05bff1587b2617641f) | [PDF](https://github.com/Javilop/erdos-719-twenty-one/blob/d1c9acaa57a057d07856ca05bff1587b2617641f/paper.pdf) |
| Packing tetrahedra on nineteen vertices | [`9c4a8d0f`](https://github.com/Javilop/erdos-719-nineteen-vertices/tree/9c4a8d0f310d3dedb30f5b7d1ee393525d0ee2f4) | [PDF](https://github.com/Javilop/erdos-719-nineteen-vertices/blob/9c4a8d0f310d3dedb30f5b7d1ee393525d0ee2f4/paper.pdf) |
| Packing tetrahedra on eighteen vertices | [`46fff236`](https://github.com/Javilop/erdos-719-eighteen-vertices/tree/46fff23656a2c482f2744aa02895f6ebc2172127) | [PDF](https://github.com/Javilop/erdos-719-eighteen-vertices/blob/46fff23656a2c482f2744aa02895f6ebc2172127/paper.pdf) |
| Packing tetrahedra on seventeen vertices | [`66a683bd`](https://github.com/Javilop/erdos-719-seventeen-vertices/tree/66a683bd06d8511bb17f26239667327e5c62abe7) | [PDF](https://github.com/Javilop/erdos-719-seventeen-vertices/blob/66a683bd06d8511bb17f26239667327e5c62abe7/paper.pdf) |
| Packing tetrahedra on sixteen vertices | [`ef5de484`](https://github.com/Javilop/erdos-719-sixteen-vertices/tree/ef5de48406c3b3e2cab18631e5d39510154498bd) | [PDF](https://github.com/Javilop/erdos-719-sixteen-vertices/blob/ef5de48406c3b3e2cab18631e5d39510154498bd/paper.pdf) |
| The Erdős–Sauer bound on fifteen vertices in rank three | [`36993ded`](https://github.com/Javilop/erdos-719-fifteen-vertices/tree/36993ded89a838093819bf0cd96f5cddb461e41f) | [PDF](https://github.com/Javilop/erdos-719-fifteen-vertices/blob/36993ded89a838093819bf0cd96f5cddb461e41f/paper.pdf) |
| The Erdős–Sauer bound through fourteen vertices in rank three | [`b7072efd`](https://github.com/Javilop/erdos-719-fourteen-vertices/tree/b7072efdcd9248149d115a23e9cab6c6e18857bc) | [PDF](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/paper.pdf) · [pinned](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/pinned.pdf) |

### Packing and covering four-sets

| Paper | Source | PDF |
|---|---|---|
| Tight families of four-sets and the bound through twenty-nine | [`08dab950`](https://github.com/Javilop/erdos-719-tight-families/tree/08dab950350e33a88115d428701059229bbee3c3) | [PDF](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/paper.pdf) |
| Conflicts of private replacements and twenty-three four-sets | [`1cdd2979`](https://github.com/Javilop/erdos-719-twenty-three/tree/1cdd2979f1fab9fd198f8cba680d5607010e5f8e) | [PDF](https://github.com/Javilop/erdos-719-twenty-three/blob/1cdd2979f1fab9fd198f8cba680d5607010e5f8e/paper.pdf) |
| Packing and covering near a triple shadow | [`ed04e9db`](https://github.com/Javilop/erdos-719-shadow-defects/tree/ed04e9db8481d575e013522ea854dcaa6602c6a1) | [PDF](https://github.com/Javilop/erdos-719-shadow-defects/blob/ed04e9db8481d575e013522ea854dcaa6602c6a1/paper.pdf) |
| Face covers for packings of size at most eight | [`07bee487`](https://github.com/Javilop/erdos-719-small-packings/tree/07bee487fa47143ce78e1e67630e7748acc6b923) | [PDF](https://github.com/Javilop/erdos-719-small-packings/blob/07bee487fa47143ce78e1e67630e7748acc6b923/paper.pdf) |
| Three weak rows in triple covers | [`213b4244`](https://github.com/Javilop/erdos-719-three-weak-rows/tree/213b424413b0feffcd26a0f8e3a5d5d7f15fc898) | [PDF](https://github.com/Javilop/erdos-719-three-weak-rows/blob/213b424413b0feffcd26a0f8e3a5d5d7f15fc898/paper.pdf) |
| Two simultaneous insertions around a packing row | [`89e4542b`](https://github.com/Javilop/erdos-719-double-insertions/tree/89e4542b140fca96346bfa374503385f85418517) | [PDF](https://github.com/Javilop/erdos-719-double-insertions/blob/89e4542b140fca96346bfa374503385f85418517/paper.pdf) |
| Rigidity and two weak rows in triple covers | [`79066fbf`](https://github.com/Javilop/erdos-719-rigidity/tree/79066fbf320efe36e73d2e83f2bb80d3a7687950) | [PDF](https://github.com/Javilop/erdos-719-rigidity/blob/79066fbf320efe36e73d2e83f2bb80d3a7687950/paper.pdf) |
| Single private replacements for four-sets | [`b705824b`](https://github.com/Javilop/erdos-719-single-replacements/tree/b705824bd5c0db395b4b46728a6eb608235197f3) | [PDF](https://github.com/Javilop/erdos-719-single-replacements/blob/b705824bd5c0db395b4b46728a6eb608235197f3/paper.pdf) |
| Products of maximum packings of four-sets | [`e73bb213`](https://github.com/Javilop/erdos-719-packing-products/tree/e73bb213d301d9bbc980db3cf5cbfb0d7bee8942) | [PDF](https://github.com/Javilop/erdos-719-packing-products/blob/e73bb213d301d9bbc980db3cf5cbfb0d7bee8942/paper.pdf) |
| Matching domains for packing and covering four-sets | [`72b103b0`](https://github.com/Javilop/erdos-719-matching-domains/tree/72b103b0295c77f5f6db0e1fc8a272d706b299f7) | [PDF](https://github.com/Javilop/erdos-719-matching-domains/blob/72b103b0295c77f5f6db0e1fc8a272d706b299f7/paper.pdf) |
| Disjoint representatives in products of four-sets | [`f379fbeb`](https://github.com/Javilop/erdos-719-representatives/tree/f379fbeb2433a459df1ae091fd00ac8e3a438429) | [PDF](https://github.com/Javilop/erdos-719-representatives/blob/f379fbeb2433a459df1ae091fd00ac8e3a438429/paper.pdf) |
| A cubic reduction for triple covers | [`ac93484e`](https://github.com/Javilop/erdos-719-cubic-reduction/tree/ac93484e10f0b2ea8abd59028290e7602ffeb744) | [PDF](https://github.com/Javilop/erdos-719-cubic-reduction/blob/ac93484e10f0b2ea8abd59028290e7602ffeb744/paper.pdf) |
| Simultaneous savings on cycles of four-sets | [`eb7a2f64`](https://github.com/Javilop/erdos-719-cycle-savings/tree/eb7a2f644fa45eabe186758b8d8af6de4bb7f09c) | [PDF](https://github.com/Javilop/erdos-719-cycle-savings/blob/eb7a2f644fa45eabe186758b8d8af6de4bb7f09c/paper.pdf) |
| Four incidences on lightly marked rows | [`ba9a70e0`](https://github.com/Javilop/erdos-719-four-incidences/tree/ba9a70e014eb90aaa7f49e9e3a9a66c57e241608) | [PDF](https://github.com/Javilop/erdos-719-four-incidences/blob/ba9a70e014eb90aaa7f49e9e3a9a66c57e241608/paper.pdf) |
| Four-set covers at small clique covering gap | [`72cb7cf0`](https://github.com/Javilop/erdos-719-clique-gap/tree/72cb7cf00a78b7f89879d1e5be9eb4014b78b440) | [PDF](https://github.com/Javilop/erdos-719-clique-gap/blob/72cb7cf00a78b7f89879d1e5be9eb4014b78b440/paper.pdf) |

### General packing methods

| Paper | Source | PDF |
|---|---|---|
| Two private replacements in every rank | [`bd968a40`](https://github.com/Javilop/erdos-719-two-replacements/tree/bd968a4027e6eaf0fdfc36650d9ea9bd08bc06fa) | [PDF](https://github.com/Javilop/erdos-719-two-replacements/blob/bd968a4027e6eaf0fdfc36650d9ea9bd08bc06fa/paper.pdf) |
| A matching distribution with local codegree bounds | [`266ad2c9`](https://github.com/Javilop/erdos-719-random-matchings/tree/266ad2c917fcdac41415a7d38f8e32b8e46f71bb) | [PDF](https://github.com/Javilop/erdos-719-random-matchings/blob/266ad2c917fcdac41415a7d38f8e32b8e46f71bb/paper.pdf) |
| Paired roots in graph links | [`12915c99`](https://github.com/Javilop/erdos-719-paired-roots/tree/12915c99bb5c2b75e72f19c22afe921b264c0d0a) | [PDF](https://github.com/Javilop/erdos-719-paired-roots/blob/12915c99bb5c2b75e72f19c22afe921b264c0d0a/paper.pdf) |
| One light face per member | [`57024319`](https://github.com/Javilop/erdos-719-light-faces/tree/570243199fdf8d595cb20432485656f1569c33e7) | [PDF](https://github.com/Javilop/erdos-719-light-faces/blob/570243199fdf8d595cb20432485656f1569c33e7/paper.pdf) |
| Switches in links of simplex families | [`b34effea`](https://github.com/Javilop/erdos-719-link-switches/tree/b34effea26c7ea733796237379eba0e2949d543e) | [PDF](https://github.com/Javilop/erdos-719-link-switches/blob/b34effea26c7ea733796237379eba0e2949d543e/paper.pdf) |

## Checking the archive

Run `python3 -B ci/index.py` to check the pinned bibliography and `python3 -B ci/supplements.py` to check the accompanying article directories. Use `python3 -B ci/index.py --download` to compare the PDFs with the SHA-256 digests in the index over HTTPS.

To check all 41 saved PDFs offline, put [MANIFEST.sha256](MANIFEST.sha256) in the directory containing the 37 repository folders. Keep each PDF under its repository name, for example `erdos-719-active-points/paper.pdf` and `erdos-719-link-covers/nine.pdf`. From that directory run

```sh
sha256sum -c MANIFEST.sha256
```

Each file should report `OK`. The index check compares the manifest byte for byte with the entries in [papers.json](papers.json), in their original order. After updating the bibliography, run `python3 -B ci/index.py --write-manifest` from this repository's root to regenerate the manifest.

The verification workflow records its commit. It validates each article's SHA256SUMS file before running `bash -euo pipefail verify.sh` from the article directory. The manifest uses paths relative to that directory, without a leading `./`, and covers all files except itself. The manifest includes README.md, paper.pdf, paper.tex and verify.sh. Passing these checks establishes only what the individual programs verify. The earlier repositories have their own verification runs.

## Attribution and licensing

Javi Lopez used OpenAI Codex extensively in the research, writing and verification. The original code in this index is available under the [MIT license](LICENSE). The explanatory text and index data are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Each linked work retains its own attribution and licensing terms.
