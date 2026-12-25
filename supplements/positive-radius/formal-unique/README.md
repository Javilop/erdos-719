# The sharp bound under unique private replacements

[Expanded statements](UniqueAudit.lean) · [General theorem](UniqueConclusion.lean) · [Equality](UniqueExamples.lean) · [Unbounded examples](UniqueSharp.lean) · [Decomposition](UniqueApplication.lean) · [Proof guide](GUIDE.md) · [Workflow](../../../.github/workflows/unique.yml)

This directory proves Theorem 2 of Javi Lopez's [Positive and unique private replacements in packings of four-sets](../paper.tex), dated 20 December 2026. Together with [Theorem 1 and Corollaries 3–4](../../private-steps/formal-four/), this covers both general bounds in [xjaq7q](https://erdosproblemaday.com/submission/xjaq7q). The two proofs share finite-set definitions. The earlier rank-four [workflow](../../../.github/workflows/four.yml) remains available separately.

## Statement

Let $F$ be any finite family of distinct four-element sets. A packing uses each triple at most once. Write $\nu$ for the largest packing size and $\tau$ for the fewest triples covering every member of $F$. A private replacement lies in $F$ outside the packing and shares a triple with just the designated packed row.

**If every position of every maximum packing has exactly one private replacement, then $3\tau \le 5\nu$.** Equality holds for the twelve tetrahedra of a 26-triple system on seven vertices, and disjoint copies give equality for every $\nu=3n$. The result also applies to the empty family and to arbitrary ambient types.

| Lean declaration | What is proved |
|---|---|
| [`UniqueAudit.checkUnique`](UniqueAudit.lean) | The cover bound with uniqueness expanded into cardinalities and quantifiers |
| [`Submission.four_extrema`](UniqueConclusion.lean) | A maximum packing and a minimum cover by triples in the shadow, with the same bound |
| [`Equality.sharp_twelve` and `sharp_fourteen`](UniqueExamples.lean) | Both equality examples, including exact packing and covering numbers and the complete tetrahedron family assertion for the first |
| [`Equality.sharp_induced_copies`](UniqueSharp.lean) | All $12n$ rows are the tetrahedra of the $26n$-triple shadow on $7n$ vertices. Their packing and cover numbers are $3n$ and $5n$. |
| [`Submission.decompose_unique`](UniqueApplication.lean) | For a triple system with $h$ triples and universal uniqueness on its tetrahedra, an actual partition into $p$ complete pieces with $p+3\nu=h$ and $3p+4\nu\le3T_3(n)$ |
| [`Submission.decompose_radius`](UniqueApplication.lean) | Under the radius-two condition of Theorem 1, an actual partition with $p+3\nu=h$ and $p\le T_3(n)$ |

All names above have prefix `PrivateCover.`. [`partitionsTriples`](UniquePartition.lean) requires each triple of the input to occur in exactly one piece. [`extremal_spec`](UniqueApplication.lean) proves that `turanThree V` is the maximum size of a tetrahedron-free triple system on the same vertex set.

These are sufficient conditions in the triple-system case of Erdős–Sauer. The unrestricted problem remains open here. The equality claims concern the cover ratio. The stronger savings for rich positions in Section 6 and the connected comparison construction in Section 9 are outside the Lean claims. The [guide](GUIDE.md) explains the independent local certificates and the changes to the written proof. No C++ output is used as a hypothesis.

## Check the proof

Start in `supplements/positive-radius/formal-unique` in a clean checkout. Use Python 3.10 or later, Git, Lake and Lean 4.36.0. The [Lake project](../../private-steps/formal-local/) pins [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
sha256sum --check SHA256SUMS
sha256sum --check inputs.sha256
cd ../../private-steps/formal-local
export LEAN_NUM_THREADS=1
lake exe cache get Mathlib.Combinatorics.Hall.Finite \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max \
  Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Union \
  Mathlib.Data.Nat.BitIndices \
  Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Perm \
  Mathlib.Data.Fintype.Prod Mathlib.Algebra.BigOperators.Ring.Finset
lake env python3 -u -B ../../positive-radius/formal-unique/verify.py --fresh
```

On macOS use `shasum -a 256 -c` in place of `sha256sum --check`. Omitting `--fresh` skips the separate final kernel replay. The [workflow](../../../.github/workflows/unique.yml) records the exact revision and uploads the transcript. The [verification script](verify.py) builds into a fresh temporary directory.

- [`inputs.sha256`](inputs.sha256) pins the two article sources and PDFs, previous Lean proofs, version lock, installer and [Sharp.lean](../lean/Sharp.lean). The latter uses Lean's older import style. In the temporary directory `historical_sharp` replaces the single `import Std` line with `module`, `public import Std` and `@[expose] public section`. It checks the resulting SHA-256. Every mathematical definition, proof and certificate is unchanged.
- The script follows the imports of `UniqueAudit`. All 195 project modules compile with warnings treated as errors. They consist of 136 previous modules, the temporary `HistoricalSharp` and 58 new modules.
- [`UniqueAudit.lean`](UniqueAudit.lean) gives 19 explicit interfaces and twelve kernel-checked rejections of bad certificates. The script makes 76 separate changes to theorem signatures. It requires exactly one type error per change on the proof line.
- Each of 1,470 theorem declarations must produce a corresponding `#print axioms` report. The allow-list is `propext`, `Classical.choice` and `Quot.sound`. A source scan also rejects proof holes, extra axiom declarations and native decision procedures.
- The final command is `leanchecker -v --fresh UniqueAudit`. It checks the whole dependency graph of the entry point.

## Credits

Javi Lopez directed the original research and the follow-up formalization. OpenAI Codex (GPT-6) assisted with the mathematical arguments, Lean proofs, certificate searches, tests and documentation. The [article and its bibliography](../paper.tex) give the earlier contributions and context, including Davis and contributors on exchanges. The [existing example proofs](../lean/Sharp.lean) are by Javi Lopez with OpenAI Codex. This extension supplies the general argument and relates those examples directly to its definitions. The automated checks make no claim of independent human review.

Software is under [MIT](../LICENSE). Explanatory material and original data are under [CC BY 4.0](../LICENSE-DATA).
