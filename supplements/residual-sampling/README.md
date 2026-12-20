# Residual sampling for packings of four-sets

Javi Lopez · 20 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Exact checks](checks/) · [Verification script](verify.sh) · [File digests](SHA256SUMS)

## The estimate

In a family of distinct four-sets a packing uses no triple twice. For each member, list the four face degrees minus one. The article gives a criterion on a table of weights indexed by these profiles. If the criterion holds, the family admits a packing of size at least the sum of those weights.

This is a self-contained account of Sections 4–7 of [Residual degrees in tetrahedron packings](https://github.com/Javilop/erdos-719-rotational-design/blob/55c47fb2daec7b7f2e7dce58b46f50e9426c5649/paper.pdf) by Javi Lopez. Equations (3)–(7) retain their original numbers. Page 3 explains how to partition by the first ordinary success and then expose that proposed success first. Each index can use a different set of positions. Page 5 shows how to combine the two directions of an adjacent pair without any independence assumption on the losses.

## Which order uses which bound?

| Order of the original triple system | Role of the estimate |
| --- | --- |
| 22 | Section 3 of the original paper uses the earlier sampling estimate and a partial design for 18 active points. It does not need (4). |
| 23 and 24 | Sections 4–7 of the original paper give the residual weights used in Section 8. |
| 25 and 26 | [A neighbourhood potential for tetrahedron packings](https://github.com/Javilop/erdos-719-johnson-potential/blob/0a849427d29d18425df1b0ac68ebd485563cf8d2/paper.pdf), Section 6, combines the residual weights with a second estimate. |
| 27 | [Persistence of active points in tetrahedron packings](https://github.com/Javilop/erdos-719-active-points/blob/85f60db9339614b4ae4e3e0ee00d597688df08da/paper.pdf), Section 9, uses both estimates. |

The order bounds also require the incidence certificates and other arguments of those articles. This supplement concerns only the sampling step and makes no change to the order range for Erdős Problem 719.

## Reproduction

From this directory use Bash, GNU coreutils, diff and Python 3.10 or later. No network access or third-party modules are required.

```sh
bash -euo pipefail verify.sh
```

- [designs.py](checks/designs.py) builds five Steiner quadruple systems and checks the matchings through all pairs. It counts the positions for every possible fully labelled nonblock and distinguished pair of indices. The example on page 3 witnesses the failure of a simultaneous restriction. Removing a block from each design tests the completeness check.
- [residual.py](checks/residual.py) generates the weights by the six rounds in the article. Its contents are identical to the generator in all three cited repositories at the linked revisions.
- [profiles.py](checks/profiles.py) takes the fifth and sixth tables as inputs and checks (5) and (7) for 74,326 sorted profiles in nine parameter pairs. It tries all eight ways of lowering the three remaining entries and maximises directly over every node. The same test rejects a missing entry, a final weight raised by one integer unit and a corrupted marginal input.
- [profiles.out](checks/profiles.out) records the minimum, sum and SHA-256 for each complete table. Hash the scaled decimal weights in increasing lexicographic order of nondecreasing profiles, one integer per line with a final LF. [designs.out](checks/designs.out) gives the counts and example.

Build the PDF with two passes of pdfLaTeX. The article and the tables use CC BY 4.0, and the software uses MIT. See [LICENSE-DATA](LICENSE-DATA) and [LICENSE](LICENSE).

## Attribution

Javi Lopez directed the work and used OpenAI Codex (GPT-6) extensively for mathematical research, proof development, coding, testing and writing. The self-contained proof reorganises the original argument and adds explicit conditioning and examples. The profile checker adapts Javi Lopez’s [direct transfer test](https://github.com/Javilop/erdos-719-rotational-design/blob/55c47fb2daec7b7f2e7dce58b46f50e9426c5649/ci/transfers.py). The design checker uses constructions and orbit representatives from his [order 27 checks](https://github.com/Javilop/erdos-719-active-points/blob/85f60db9339614b4ae4e3e0ee00d597688df08da/ci/identities.py).
