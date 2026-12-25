# A radius-six criterion for the sharp cover bound

[Theorem and proof](GUIDE.md) · [Expanded Lean statements](RadiusAudit.lean) · [Verification workflow](../../../.github/workflows/six.yml) · [Original theorem](../formal-unique/)

This supplement strengthens Theorem 2 of Javi Lopez's [Positive and unique private replacements in packings of four-sets](../paper.tex). The improvement is a separate result. The cited article assumes uniqueness at **every** maximum packing.

## Result

Let $F$ be any finite family of four-sets. A packing contains no two distinct rows sharing a triple. Let $\nu$ be the maximum size of a packing and $\tau$ the fewest triples covering all of $F$. A private replacement of $u$ in a packing $N$ lies in $F\setminus N$ and shares a triple with $u$ and with no other packed row.

Fix a maximum packing $M$. Consider each packing $N$ of the same size with $|M\setminus N|\le 6$, including $M$.

1. Require that every position of $N$ has exactly one private replacement.
2. Count the pairs of positions whose private replacements share a triple. Require this number at $N$ to be at most its value at $M$.

**These two local tests imply $3\tau\le 5\nu$.** The Lean count uses ordered pairs and includes the diagonal. It equals $\nu$ plus twice the count of unordered distinct pairs under the first test.

For any supplied maximum $M$, both tests can be checked by enumerating the choices of at most six removed and inserted rows. This assumes maximum cardinality has already been established. The [search theorem](RadiusSearch.lean) also gives an alternative from any such starting point. In at most $\nu^2$ strictly improving steps one reaches a qualifying packing or a neighbourhood with an explicit failure of uniqueness. The Lean proof establishes existence and the step bound. It does not formalize running time.

## What changes

- [Every family satisfying the original hypothesis satisfies the new one](RadiusSearch.lean). The constant $5/3$ remains sharp, including for all tetrahedra of a triple system. [Equality](RadiusConsequence.lean) holds at each packing size $3n$ by the original disjoint-copy examples.
- [Strict separation](CycleSeparation.lean) holds for each $m\ge 7$. On $2m$ points there are $3m$ tetrahedra with packing and covering numbers both $m$. Both tests hold at every distance below $m$ from a particular maximum packing. At distance $m$ another maximum packing has no private replacement at any position. The separating examples and the equality examples serve different purposes.
- For a triple system with $h$ edges whose full tetrahedron family passes the criterion, [`decompose_local`](RadiusSearch.lean) gives an actual partition into $p$ single triples and complete four-vertex pieces in total, with $p+3\nu=h$ and $3p+4\nu\le 3T_3(n)$. Here $T_3(n)$ denotes the maximum size of a tetrahedron-free triple system on the same vertex set. The unrestricted Erdős–Sauer problem remains open in this work.

## Reproduce the checks

Use a clean checkout, Python 3.10 or later, Git, Lake and Lean 4.36.0. The [base project](../../private-steps/formal-local/) fixes [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Begin in `supplements/positive-radius/formal-six`.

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
  Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.Prod Mathlib.Algebra.BigOperators.Ring.Finset
lake env python3 -u -B ../../positive-radius/formal-six/verify.py --fresh
```

On macOS use `shasum -a 256 -c` in place of `sha256sum --check`. Omitting `--fresh` skips the separate final kernel replay.

The [script](verify.py) builds a fresh dependency graph for `RadiusAudit`. It checks all [pinned inputs](inputs.sha256), including the exact sources of the earlier theorem. The 19 modules listed in `REVISED` use the versions in this directory. The 39 other modules of [formal-unique](../formal-unique/) are compiled directly from their pinned sources. Eleven additional Lean files contain the new statements, search, applications, separating examples and controls. The original directory and [workflow](../../../.github/workflows/unique.yml) remain available separately.

The resulting build has 206 modules, including 136 earlier modules and one temporary header adaptation of [Sharp.lean](../lean/Sharp.lean). The script checks the hashes of both the input and adapted file. It compiles with warnings treated as errors, checks 1,575 theorem dependency reports against `propext`, `Classical.choice` and `Quot.sound`, and requires rejection of 76 earlier and 53 new changes to statements. The source also contains 17 rejection checks across the two audit modules. The last command is `leanchecker -v --fresh RadiusAudit`.

## Credits and scope

This work extends the combinatorial proof and Lean development by Javi Lopez with OpenAI Codex. OpenAI Codex (GPT-6) assisted in developing the local criterion, the separating cycles, the proofs and their verification. For earlier results and credits see [the article](../paper.tex) and [the general proof guide](../formal-unique/GUIDE.md). No independent human review or claim of priority is implied.

Software is under [MIT](../LICENSE). Explanatory material and original data are under [CC BY 4.0](../LICENSE-DATA).
