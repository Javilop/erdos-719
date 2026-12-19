# A multiplicity balance for covers of four-sets

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Article index](../../README.md) · [Erdős, Section IV.3](https://users.renyi.hu/~p_erdos/1981-16.pdf#page=8)

For a finite family of distinct four-sets, let $N$ count the members and $p$ count the triples they contain. A packing has no repeated triple. Write $m$ for the maximum packing size and $\tau$ for the fewest triples covering all members.

## Results

**Theorem 1.** Suppose every five points support at most three members, and each triple lies in at most four members. If $851N\ge844p$, then $\tau\le3m$. For a nonempty family the numerical condition is an average degree of at least $3376/851$ over the active triples. If every active triple has degree four, the stronger conclusion is

$$
\tau\le (3-105/9389)m.
$$

For the family of all tetrahedra of a triple system, the five-point condition is equivalent to the absence of a complete triple system on five points. Section 12 gives the decomposition consequence for Erdős Problem 719.

**Theorem 2.** Take any family and fix any maximum packing. Let $q$ be the sum of $4-d(f)$ over its $4m$ triples, where $d(f)$ counts all members containing $f$. Let $x_4$ count outside members touching four packed members. The support term $b$ in Section 2 is zero if every five points support at most three members. In general

$$
6\tau\le 18m + p-N-q+b-x_4.
$$

In particular $p-N+b\le q+x_4+5$ suffices for the threefold bound. This test permits unbounded degrees. Section 11 gives connected examples on which the earlier [mixed degree test](https://github.com/Javilop/erdos-719-four-incidences/blob/ba9a70e014eb90aaa7f49e9e3a9a66c57e241608/paper.pdf) fails at every maximum packing.

## Proof and references

The proof combines two bounds on the same minimum. The assignment for rows with one private replacement is from [Single private replacements for four-sets](https://github.com/Javilop/erdos-719-single-replacements/blob/b705824bd5c0db395b4b46728a6eb608235197f3/paper.pdf), Lemma 3 and Sections 6–13, reproduced in the appendix. A joint payment handles two books that obstruct each other. The second bound uses [Henning and Yeo, Theorem 7](https://arxiv.org/abs/1802.01825v1) on the linear hypergraph whose vertices are active triples. The proof counts effective vetoes between lists to bound the number of triples that disappear without payment when purchasing triples of degree four. These results concern sufficient conditions for the decomposition bound.

## Verification

Run the following command in this directory with Bash, Python 3.11 or later and `diff`. No external Python packages, network access, Lean or LaTeX are required for these checks.

```sh
bash verify.sh
```

- [local.py](checks/local.py) normalizes a book and its two tips on six points and allows two further names for another owner and its private option. These names suffice because both sets change just one point from the previous set. The test checks the shape of the two possible clashes, all 16 subsets of the cross-contacts of a reciprocal pair and a control that removes one purchase. The list check enumerates all 79 deletion masks of weight at most two and all four veto choices at each of six pairs. It tests all 323,584 systems using masks for the 81 assignments. Two negative controls use three deleted alternatives or allow double vetoes. [Output](checks/local.txt)
- [terminal.py](checks/terminal.py) checks the directed veto count, the zero excess rule and inequality (6) on 36,964 normalized list systems. It sorts lists and discards vetoes outside their intersection. It includes a test rejecting coefficient six in place of seven. [Output](checks/terminal.txt)
- [six.py](checks/six.py) computes packing and cover sizes by exact branching on the first member for every one of the 32,768 families on six labelled points. For all 100,216 pairs of a family and a maximum packing it checks the incidence equations, the first cover price and the combined bound. No long-book correction is needed on six points. [Output](checks/six.txt)
- [examples.py](checks/examples.py) verifies the examples by ordinary sets, including closure under taking all tetrahedra of the shadow. It exercises the successive degree-four purchases, checks three- and four-owner rows and tests the need for the support and long-book terms in their respective inequalities. In the regular example, a partition of the graph on the three two-point classes into four perfect matchings yields a packing of 48 members with an equal cover. [Output](checks/examples.txt)

The common repository check validates [SHA256SUMS](SHA256SUMS). To verify the file digests independently with GNU coreutils, run `sha256sum -c SHA256SUMS`.

### Lean 4

With Lean 4.34.1 on the path, the following also checks the Lean files and compares their axiom reports with the archived logs.

```sh
CHECK_LEAN=1 bash verify.sh
```

[Alternative.lean](lean/Alternative.lean) proves the normalized list assertions in Sections 7–9 using `bv_decide` with native certificate checking. Three bits represent a list. A pair mask has at most one bit set. Clearing the lowest set bit twice detects at most two omissions in the twelve list positions. Two further checks bound the singleton veto count and the excess at a high face. For the zero excess rule the first list is distinguished, and positions can be permuted. [Axiom report](lean/Alternative.log)

[Balance.lean](lean/Balance.lean) checks nine integer deductions using `omega`, including the signed balance inequality, the count of eliminated faces, the threshold and the improvement in the regular case. [Axiom report](lean/Balance.log)

The combinatorial reductions, payment arguments and use of prior theorems are proved in the article. The finite computations are supplementary.

### Rebuilding the article

Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in a separate build directory containing the source. This uses pdfLaTeX with MathPazo and the standard packages listed in the preamble.

## Attribution and licensing

Javi Lopez directed the research and used OpenAI Codex (GPT-6) extensively in developing and checking the proof, preparing the manuscript and writing the programs. The article, source text and data are [CC BY 4.0](LICENSE-DATA). The original code is [MIT](LICENSE).
