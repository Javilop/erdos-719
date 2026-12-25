# Two private steps, with arbitrary private lists

[Theorem statements](Statements.lean) · [Proof guide](GUIDE.md) · [Article](../paper.pdf) · [Verification workflow](../../../.github/workflows/closure.yml)

This directory proves Theorems 1 and 2 of Javi Lopez's [20 December paper](https://github.com/Javilop/erdos-719/blob/71448ccb450afc36711b3a05348d785cbe43eb39/supplements/private-steps/paper.tex) in the two ranges covered by [submission x6azcr](https://erdosproblemaday.com/submission/x6azcr). The source of the paper is unchanged. The proofs allow arbitrarily many private rows at a position, equal added points and repeated directions.

Let $F$ be any finite family of distinct $k$-sets, with **$k=3$ or $k\ge5$**. A packing $M\subseteq F$ has no face shared by two members. A face has $k-1$ elements. Both theorems assume $M$ is maximum. Neither needs a nonempty family or a finite ambient type.

| Lean declaration in `PrivateCover.Submission` | Test on the chosen maximum packing | Faces sufficient |
|---|---|---|
| [`global_bound`](Statements.lean#L63-L68) | Every position has a private replacement initially and after each sequence of one or two steps. The list is recomputed in the current packing. | $(k-1)\lvert M\rvert$ |
| [`local_bound`](Statements.lean#L71-L77) | $D\subseteq M$ contains every initially empty position. Test the induced families on connected triples disjoint from $D$ that include an original single. | $(k-1)\lvert M\rvert+\lvert D\rvert$ |

Each conclusion exhibits a finite family $C$ of faces with the stated size bound and proves inclusion of some member of $C$ in **each** row of $F$. Thus the minimum cover size satisfies the same bound. [`pairs_cover_triples`](PrivateSteps.lean) spells out the rank-three specialization with at most $2\lvert M\rvert$ pairs.

These are sufficient conditions for covers. For complete simplex families the global bound gives the corresponding conditional decomposition inequality by the counting argument in [Section 1](../paper.tex#L80-L92). The Lean endpoint here is the face cover. The unrestricted Erdős–Sauer problem, the separate rank-four argument, the further savings of Section 11 and the separation examples of Section 12 are outside this endpoint.

## Reproduce

Use Python 3.10 or later, Git, Lake and Lean 4.36.0. Run in a clean checkout before any Lake builds there. The commands below start in `supplements/private-steps/formal-closure`. The sibling [formal-local](../formal-local/) supplies the toolchain, Lake project, lock file and ten previously published Lean modules. Mathlib is pinned to [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
sha256sum --check SHA256SUMS
sha256sum --check inputs.sha256
cd ../formal-local
export LEAN_NUM_THREADS=1
lake exe cache get Mathlib.Combinatorics.Hall.Finite \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max \
  Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Union \
  Mathlib.Data.Nat.BitIndices
lake env python3 -u -B ../formal-closure/verify.py --fresh
```

On systems without `sha256sum` use `shasum -a 256 -c` for each manifest. Lake creates its dependency directory in `formal-local`. The verification script compiles the project modules into a new temporary directory, one at a time, and removes that directory on exit. Omitting `--fresh` skips the final independent replay.

## What to check in the log

- [`verify.py`](verify.py) traverses the actual imports of `ClosureAudit`. All 122 modules, including the ten in the sibling project, must compile with warnings treated as errors.
- [`ClosureAudit.lean`](ClosureAudit.lean) has 15 positive signatures and five concrete checks of corrupted proof trees. Lean proves every corrupted input returns `false`. The verifier then changes 45 signatures and requires a type mismatch on precisely the original proof line for each. These controls check sensitivity to the stated interfaces.
- Each of the 960 public theorem declarations has a `#print axioms` report. The allow-list is `propext`, `Classical.choice` and `Quot.sound`. A declaration using only a subset passes. The source scan rejects proof holes, extra axiom declarations and native decision procedures.
- `leanchecker -v --fresh ClosureAudit` replays the compiled development and imported dependencies in a fresh kernel. The Actions run records its revision, Lean version and combined output. The original C++ and Python finite checks remain available independently in the paper directory.

## Credit and licence

Javi Lopez directed the research. OpenAI Codex (GPT-6) assisted in developing and drafting the arguments and produced this Lean formalization, the proof certificates and the verification scripts. See [the earlier local supplement](../formal-local/README.md) for the previous subcases. The new proofs use its definitions, local restriction lemmas and geometric facts. The [proof guide](GUIDE.md) identifies changes to the written arguments. No independent human review is claimed. Lean and Python code in this directory use the [Apache 2.0 licence](../formal-directions/LICENSE-APACHE). The article's [licence](../LICENSE-article.md) applies to the explanatory text.
