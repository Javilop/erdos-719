# Persistence after deletion at any active point

Javi Lopez · 19 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Verification script](verify.sh) · [Lean arithmetic](Arithmetic.lean) · [Checksums](SHA256SUMS)

This strengthens [Theorem 2 of Persistence of active points in tetrahedron packings](https://github.com/Javilop/erdos-719-active-points/blob/85f60db9339614b4ae4e3e0ee00d597688df08da/paper.pdf) at every order.

Fix an active point $x$ of a family of four-sets. Let $p_x$ be the packing number of its triple link, with no repeated pair. Choose **any** other point $v$ and **any** packing of triples in the link of $v$. Delete all four-sets through $v$ and those containing a chosen triple. Write $r_x$ for the number of surviving four-sets through $x$.

* If the pair cover number of the link of $x$ exceeds $2p_x$ and every active pair graph through $x$ is irreducible in the sense of Section 1, then $79r_x\ge 14p_x+62$.
* If, in addition, deleting any packing $M$ from the link of $x$ leaves a family needing more than $2|M|$ pairs, then $43r_x\ge 12p_x+24$.

Corollary 4 proves the stronger bound both in an inclusion-minimal violation of the triple cover bound for four-sets and in a rank-three counterexample to the decomposition bound with the fewest triples at a fixed order. The results are necessary conditions for such obstructions. They impose no condition on the links after deletion.

## Reproduction

The proof in the paper is self-contained and independent of the finite checks. Run the following in this directory using Bash, GNU coreutils, diff and Python 3.11 or later with its standard library.

```sh
sha256sum -c SHA256SUMS
bash -euo pipefail verify.sh
```

[verify.py](verify.py) checks the two affine identities of Section 7 on a scaled coordinate basis and the origin. It tests all labelled graphs on two through six active vertices for irreducibility, enumerates deletions and local matching choices for the irreducible graphs and checks the graph inequalities directly. It then starts from all triples on six labelled points and removes each possible family with no repeated pair. These 271 examples have point graphs obtained from the complete graph on five vertices by removing a matching. The program treats a fixed active point and an additional inactive point as the centre, tries every matching there, computes exact packing and cover sizes and checks the two colour choices. The [counts](counts.txt) are reproducible. Four [negative controls](negative.txt) test the graph assumption, both identities and an excessive saving.

The optional [Lean file](Arithmetic.lean) checks nine arithmetic implications from explicit hypotheses, including the final bounds. The combinatorial inputs are proved in the paper. With Lean 4.34.1 and its standard library, run `lean Arithmetic.lean`. The output is recorded in [lean.txt](lean.txt).

Run `pdflatex paper.tex` twice to resolve cross-references. The archived PDF was built with pdfTeX in TeX Live, Latin Modern and the packages listed in the source.

## Attribution and licensing

The paper cites the link reduction by C. Davis and contributors and the earlier graph results used here. Javi Lopez used OpenAI Codex (GPT-6) extensively in the research, proof development, checking, programming and writing. The paper, exposition and data are [CC BY 4.0](LICENSE-DATA). The original verification code is [MIT](LICENSE).
