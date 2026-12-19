# Private squares in packing and covering

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [TeX source](paper.tex) · [Checks](checks/) · [Article index](../../README.md)

A face is a $(k-1)$-set. For a finite family of $k$-sets let $\nu$ be the maximum size of a packing with no shared face, and let $\tau$ be the minimum number of faces covering every member by inclusion.

## Result

At a row $U$ of a maximum packing $M$, a private replacement touches only $U$. A private square replaces $U$ and one partner by two mutually avoiding members, each touching exactly those two rows. The square base is their common $(k-2)$-set. Count each partner once.

For $a\in U$, count all exchanges retaining $a$ in every inserted member. Put $a$ in $A_U$ if this count reaches $k$. For $k\ge4$, also put every point of a base $D$ in $A_U$ if the number of square partners on $D$ plus the number of distinct tips of private replacements containing $D$ is at least $k-1$.

Theorem 1 gives
$$
\tau\le\sum_{U\in M}\bigl(k-\min\{k-1,|A_U|\}\bigr).
$$
For even $k\ge4$ cap each summand at $k-1$ if the row has at least two private replacements. In particular, three square partners on a common pair suffice to charge at most two triples at a four-set. Corollary 2 gives the factor three whenever these and other savings compensate the rows charged four.

This is a sufficient criterion for cases of [Erdős Problem 719](https://erdosproblemaday.com/problem/719). Section 7 gives an unbounded family of tetrahedra without private replacements at any maximum packing. The example separates this criterion from the independent matching and cycle domain hypotheses at the maximum packing size. The two-colour example in Section 6 shows failure of the prescribed cover if the threshold of three square partners is lowered to two. The example concerns that prescription alone.

The private-move selection and even-uniformity purchases build on [Two private replacements in every rank](https://github.com/Javilop/erdos-719-two-replacements/blob/bd968a4027e6eaf0fdfc36650d9ea9bd08bc06fa/paper.pdf). The new selection argument allows a private replacement or a simultaneous change of two rows, including contacts between different owners' lists. The PDF gives the proofs and pinned comparisons.

## Verification

Run the following command from this directory. The regular check needs Bash, Python 3.9 or later and `diff`. It uses no external Python packages, network access or Lean installation.

```sh
bash verify.sh
```

The script compares the result with [the recorded output](checks/expected.txt). The common repository check validates [SHA256SUMS](SHA256SUMS) before running each article's script. To check the files separately on a system with GNU coreutils, use `sha256sum -c SHA256SUMS`.

- [cover.py](checks/cover.py) constructs the faces of Theorem 1 from an explicitly supplied maximum packing of a family of integer sets. The function `construct(family, packed)` takes two sets of frozensets and returns the purchases, budget and eligible points by row. It checks uniformity, the packing, inclusion-maximality, pairwise contact among private replacements at a row and the output cover. The caller is responsible for maximum cardinality.
- [verify.py](checks/verify.py) compares literal intersections with the two transposition rules. At two fixed owners of a four-set it tests 134 choices on each side. The two outside points and six fresh points suffice since three choices use at most six tips. It checks 17,020 jointly legal pairs, including 764 conflicts. For each fixed choice it checks that two different opposing choices, with no repeated partner, cannot both conflict with it in a common packing. The owner roles are symmetric.
- The script exercises a shared partner and two mixed lists with one or two short owners. The mixed-list packings are designed to admit an augmentation. It also checks all families on $k+2$ points containing a prescribed maximum packing, using one packing per size up to relabelling. Complementary pairs of packed sets form a matching. This gives 274 nonempty inputs for $k=3$ and 4,981 for $k=4$. It checks additional common-base, mixed and varying-base families for $3\le k\le9$.
- The two-colour example has exact packing number nine by a branch recurrence on the contact graph. All eight colour assignments fail and the modified purchases miss exactly the specified member. Splitting one tip raises the optimum to ten. In the eight-core example the program reconstructs the family from its triple shadow, obtains 448 tetrahedra, checks the optimum of four in a representative block and verifies 112 packed members and 224 purchases. The blocks are isomorphic.
- Further controls exercise the forced safe omission at a row with two private tips for even $4\le k\le12$, a wrong omission, an incomplete square and five malformed or insufficient packings.

### Lean 4

[Conflicts.lean](checks/Conflicts.lean) gives a symbolic proof of the contact rule and the matching assertion of Lemma 3 in normalized coordinates. It uses Lean 4.34.1 with the default prelude. With this version installed, run

```sh
CHECK_LEAN=1 bash verify.sh
```

The two `#print axioms` commands report [no axioms](checks/lean-expected.txt) for `PrivateSquares.contact_rule` and `PrivateSquares.matching`. The proof uses the following normalized inputs.

- An owner has a common symbol for its omitted point and its outside point. A move at owner $i$ has an omitted pair and an outside pair. Each pair consists of $i$ and the corresponding deletion or tip symbol. Contact means equality of one pair and nonempty intersection of the other. Indeed the size of the intersection of two moves is $k-4$ plus the sizes of the two pair intersections.
- A square partner has three omitted and three outside symbols, one of each being its owner's symbol. A move touches that partner exactly when both of its pairs are contained in the corresponding triples. Its intersection with the partner has size $k-5$ plus the two intersection sizes. The hypothesis `Respects` says that a move touching such a partner must belong to a square using it.
- At a fixed owner, a choice has distinct deletions and tips across its different moves. Distinct choices share no move or partner. The two owners differ, and a move cannot delete another owner's omitted point while adding that owner's outside point.

The translation of actual sets into these inputs, the simultaneous selection in Lemma 4 and the covering theorem are proved in the article. The finite Python checks and the normalized Lean result have the scopes described above.

## Rebuilding the PDF

Use a TeX installation with pdfLaTeX, MathPazo, Latin Modern, TikZ and the packages listed in the preamble. Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in a separate build directory containing a copy of the source. Keep auxiliary files outside this directory so the manifest remains exact.

## Attribution and licensing

Javi Lopez directed this research and used OpenAI Codex (GPT-6) extensively in developing and checking the arguments, preparing the manuscript and writing the verification code.

The article and explanatory text are available under [CC BY 4.0](LICENSE-article.md). The original verification code is available under the [MIT licence](LICENSE).
