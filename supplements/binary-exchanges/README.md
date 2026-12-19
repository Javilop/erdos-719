# Two scales of exchange in simplex decompositions

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Article index](../../README.md) · [Erdős Problem 719](https://www.erdosproblems.com/719)

An $r$-graph $H$ has $r$-sets as faces. Its rows are the $(r+1)$-sets whose faces are all present. A packing of rows repeats no face. With $\nu(H)$ the maximum packing size, the least number of parts in a decomposition into rows and individual faces is $D(H)=|H|-r\nu(H)$.

A reduction replaces $H$ by $K$ on the same points and stores a packing of $j$ old rows. Every remaining row must be old and avoid all faces of the stored packing. Write $d=|H\setminus K|$ and $e=|K\setminus H|$. The gain $g=rj+e-d$ must be nonnegative. Then $D(H)+g\le D(K)$. Call a reduction with $j=0$ an exchange.

## Results

**Theorem 1** gives an infinite sequence for every fixed $r\ge3$.

* There is just one nonidentity exchange, even allowing changes to arbitrary faces. It replaces $\Theta_r(n^r)$ faces and erases $\Theta_r(n^{r+1})$ rows.
* Among all nonidentity reductions, the least possible number of deletions is $\Theta_r(n^2)$. This allows simultaneous insertions and an arbitrary compatible packing. The upper bound uses a Steiner triple system. At every core of $r-1$ points the full matching and insertion test of [Inserting missing faces](../hole-exchanges/paper.pdf) admits only the identity.
* For an integer $b\ge1$, put $k=100r$, $\ell=r-2$ and $t=(k-1)b$. At order $n=(k^2+8k+2\ell)b$, the exchange replaces exactly $(2b)^\ell kbt$ faces. The maximum packing size among erased rows is $(2b)^\ell kb\lfloor t/2\rfloor$. Deleting the remaining faces of those packed rows gives a reduction with this much gain.

Section 2 gives a polynomial test when each block of a supplied template has two settings and each possible row meets at most two blocks. Implications and prohibitions are evaluated by reachability. The test detects the unique exchange in Theorem 1. Sections 6–8 prove its uniqueness without any restriction to the template.

**Theorem 2** gives the quadratic lower bound from local estimates. Each star is tested with some violations allowed. An inserted face or a retained face of a stored row must contain a core with linearly many deletions if all faces have linearly many old completions. Summing over such cores costs an overlap term bounded by a constant times the square of their number. Sections 12–15 verify the hypotheses for the construction.

**Theorem 3** allows an arbitrary $r$-graph $K$ on the same points. If $z$ is the number of new rows, $\kappa=kb$ and $H^*$ is the graph after the full exchange, then

$$
\min\{|K\triangle H|,|K\triangle H^*|\}\le (24+416k)(|H|-|K|+5z/\kappa).
$$

Even with $z=0$, a coefficient of at least $2k-1$ is necessary. For fixed $r$, every sequence joining the two configurations with size loss $o(n^r)$ and $o(n^{r+1})$ new rows uniformly at every step must make a jump changing nearly all the faces on which the configurations differ.

These bounds concern the size of one step under the stated rules. They give no counterexample to the decomposition inequality.

## Verification

Run the following command from this directory using Bash, Python 3.11 or later and `diff`. The checks use the Python standard library and local files.

```sh
bash verify.sh
```

* [logic.py](checks/logic.py) checks all 4,096 implication and prohibition systems on three blocks, with all eight seed sets. It compares all 19,200 assignments of 600 reproducible simplicial templates with direct construction of the resulting rows. Five controls test potential errors involving propagation, conflicts, higher arity and surviving contacts. [Output](checks/logic.txt)
* [instance.py](checks/instance.py) generates ordered point types with exact multiplicities through row size. The cases $(r,b)=(3,1),(3,5),(4,2)$ use 5,690, 7,683 and 292,679 ordered row signatures. The checks include face and erasure counts, absence of new rows, degree and completion bounds, and the adjacency claims used for clean insertions. [Output](checks/instance.txt)
* [packing.py](checks/packing.py) constructs edge-disjoint matchings and tests every lifted row and face for five smaller examples in ranks three through six. Seven terminal groups suffice for these packing checks. The rigidity bounds in the paper use $100r$ groups. This script also checks every pair in the Bose systems of orders $3,9,\ldots,75$. [Output](checks/packing.txt)
* [threshold.py](checks/threshold.py) checks the incidence counts in Sections 9–11 directly in ranks two through four, including cases with two retained faces of a stored row and a single insertion. Of 180 further reproducible trials, 179 have positive minimum completion count and enter the totals. The tests need only row containment and packing compatibility, so the size budget is left unrestricted. Output columns count cores with many deletions, deletions, insertions, the three classes of packed rows and defects summed over those cores. [Output](checks/threshold.txt)
* [stability.py](checks/stability.py) checks the source and destination graph by direct incidence in ranks three through six with three to five terminal groups. It checks every vertex degree by type, the maximum number of edges blocked by one face, and all possible new rows in the example of Section 20. Omitting the extra deletions leaves new rows in all five tests. [Output](checks/stability.txt)

To verify the manifest independently, run `sha256sum -c SHA256SUMS` with GNU coreutils.

### Lean 4

With Lean 4.34.1 on the path, the following also checks the Lean certificate and compares its axiom report to the saved log.

```sh
CHECK_LEAN=1 bash verify.sh
```

[Binary.lean](lean/Binary.lean) uses `Std`. In the abstract relation of forbidden settings, `sat` gives the implication and conflict description, `least` proves minimality of the reachable set and `criterion` proves the extension test. The theorem `witness` verifies distinct deletion witnesses from the incidence assumptions in Section 10. The statements `rigidity`, `aggregate` and `lift` check the final arithmetic deductions from explicit count hypotheses, with the variable $q$ scaled by $\kappa$ in `rigidity` and an integer margin in `aggregate`. The statements `perturbed` and `routed` verify the arithmetic of Theorem 3, scaling face counts by $\kappa$ to keep the deductions integral. The closure criterion uses classical logic. See the [axiom report](lean/Binary.log).

The construction, its geometric arguments, the counting estimates supplying the hypotheses and the general packing arguments are proved in the article. The finite computations are supplementary.

### Rebuilding the article

Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in a separate build directory containing the source. This uses pdfLaTeX with MathPazo, TikZ and the other standard packages listed in the preamble.

## Attribution and licensing

Javi Lopez directed this work and used OpenAI Codex (GPT-6) extensively in the mathematical research, proof development, computations, verification and writing. The article, source text and data are [CC BY 4.0](LICENSE-DATA). The original code is [MIT](LICENSE).
