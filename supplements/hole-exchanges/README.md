# Inserting missing faces in the Erdős–Sauer decomposition problem

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Article index](../../README.md) · [Erdős Problem 719](https://www.erdosproblems.com/719)

For an $r$-uniform hypergraph $H$, let $h$ count its faces and $m$ be the largest number of complete simplices on $r+1$ points with no repeated face. The least possible number of parts in a decomposition into simplices and single faces is $D(H)=h-rm$. The results here give sufficient conditions for $D(H)\le T_r(n)$, where $T_r(n)$ is the largest possible size of a simplex-free hypergraph on the same $n$ points.

## Results

Fix a core $A$ of $r-1$ points. A position $x$ outside $A$ is present if $A+x\in H$ and is a hole otherwise. Two positions are adjacent if all the faces of $A+x+y$ other than $A+x$ and $A+y$ belong to $H$. This graph $B$ includes the holes.

* **Theorem 1** gives the exact maximum number of simplices that can be stored in an exchange with prescribed star deletions. The inserted holes must be independent, with all present neighbors deleted. The matching condition on present positions is independent of which eligible holes are inserted.
* **Theorems 2–3** give a necessary expansion condition at every core of an extremal counterexample chosen as in Section 4. Its equivalent formulation uses permutations on every restricted domain and excludes bipartite components on the active positions. Testing expansion with at most $k$ holes takes polynomial time in $n$ and $\binom{n}{r}$ for each fixed $k$.
* **Theorem 4** proves NP-completeness for two unrestricted local decisions at a specified core, even in rank three. These are failure of expansion and existence of a progressive exchange. This concerns the local tests only.
* **Theorem 5** weights each residual bipartite component $T$ by $|V(T)|-b_2(T)$, where $b_2(T)$ is the most edges that can be kept with maximum degree at most two. A tree with four branches illustrates a consequence beyond expansion.
* **Theorem 6** permits prescribed internal matchings together with independently matched vertices. It works with nonbipartite residual components too. For a bipartite component it strengthens the weight using the largest residual matching number after deleting a maximum matching. With a perfect matching one can use the smallest residual matching number. Section 9D excludes this last substitution in general.
* **Sections 9B–9C** give an unbounded separation at a specified core in rank three. Theorem 5's inequalities hold for every choice of payments and holes there. Nevertheless an exchange gives gain $3t-1$ for any positive integer $t$. Every progressive exchange at that core requires at least $t$ insertions and at least $2t+1$ stored tetrahedra.

In an exchange storing $j$ simplices, inserting $w$ holes and deleting $y$ star faces, the gain is $j+w-y$. A sequence ending with no simplex certifies a decomposition of the original hypergraph using at most $T_r(n)$ parts if the total gain is nonnegative.

Sections 10–12 give a family on $7\ell$ points for each $\ell\ge3$, of limiting density $204/343$. Every initially active pair passes all expansion tests. For one prescribed deletion, progress requires $\ell$ insertions and $\ell$ stored tetrahedra together. Three stages store $3\ell^3$ tetrahedra and certify the decomposition bound. The necessity concerns those prescribed deletions. The example makes no optimality claim.

## Related work

The article draws on Davis and contributors' [link reduction](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md) and [exchange rule](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/EXCHANGES.md), and on the tree count in Section 28 of [Tight families of four-sets](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/paper.pdf). The graph on holes here permits simultaneous insertions for a local matching, with no assumption that the matching extends to a maximum packing.

The special matching parameters and the ten-vertex tree in Section 9B are from the literature. See [V. Mkrtchyan, pp. 2–3 and Figure 1](https://arxiv.org/abs/2409.16324v2). The arguments here use the tree in a construction for the local exchange tests.

## Verification

Run the following command in this directory with Bash, Python 3.11 or later and `diff`. No external Python packages, network access, Lean or LaTeX are required for these checks.

```sh
bash verify.sh
```

* [links.py](checks/links.py) compares the formula of Theorem 1 to 319,488 matching tests on all labelled graphs on five positions. For all graphs on four positions it checks 5,184 restricted domains, including the permutation and prescribed arc tests. The weighted lower bound is compared to the exact optimum over supersets of each deletion set for all 249 graphs on five positions with strict expansion on their active vertices. It checks the tree example by enumeration. Four controls test using only the full domain, inserting adjacent holes, leaving a matched position with an uncovered neighbor and omitting an opposite-face deletion. [Output](checks/links.txt)
* [components.py](checks/components.py) checks 34,188 prescriptions of Theorem 6 over the same five-position graphs. It tests the two exchanges for $t=1,2,7$, checks all deletion sets at $t=1$ and reproduces the cost table over the 33 matchings in Section 9D. A fifth negative control rejects the invalid path weight by checking all 32,767 nonempty deletion sets on 15 positions. [Output](checks/components.txt)
* [exchanges.py](checks/exchanges.py) builds every hypergraph on five points in ranks two through four, plus 50 reproducible inputs on seven points in each of ranks four and five. At every core it checks all choices of deletions, insertions and matchings against the actual simplex families before and after the move. Maximum packings are computed independently by branching on one simplex. [Output](checks/exchanges.txt)
* [example.py](checks/example.py) generates the triple systems in Sections 10–12 for $\ell=3,4,5$. It checks the complete simplex family, hole completion counts, expansion at active pairs up to within-class symmetries, the stated failure at an inactive pair, the individual moves, the intermediate families and the final packing. [Output](checks/example.txt)

The common repository check validates [SHA256SUMS](SHA256SUMS). To check independently, use `sha256sum -c SHA256SUMS` with GNU coreutils.

### Lean 4

With Lean 4.34.1 on the path, the following also checks the Lean certificate and compares its axiom report with the saved log.

```sh
CHECK_LEAN=1 bash verify.sh
```

[Certificate.lean](lean/Certificate.lean) uses `Std`. The theorem `projection_iff` proves the projected admissibility equivalence with decidable deletion and matching predicates. The theorems `lift_present`, `lifts_avoid` and `surviving_rows` transfer the relevant conditions to an abstract incidence model. They assume the indicated structural properties of star faces, opposite faces and rows. The theorem `step` checks the cost deduction from the count of remaining faces and the packing extension inequality. [Axiom report](lean/Certificate.log)

The specialization of the incidence assumptions to simplices, the counting and matching arguments, the algorithms and the general examples are proved in the article. The table in Section 9D is a finite enumeration in the proof of that example.

### Rebuilding the article

Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in a separate build directory containing the source. This uses pdfLaTeX with MathPazo, TikZ and the other standard packages listed in the preamble.

## Attribution and licensing

Javi Lopez directed this work and used OpenAI Codex (GPT-6) extensively in the mathematical research, proof development, computations, verification and writing. The article, source text and data are [CC BY 4.0](LICENSE-DATA). The original code is [MIT](LICENSE).
