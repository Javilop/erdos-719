# A direct Lean proof of the triple reduction

[Statement](ApexAudit.lean#L22-L29) · [Mathematical argument](ARGUMENT.md) · [Proof guide](GUIDE.md) · [Original paper](../paper.pdf) · [Workflow](../../../.github/workflows/apex.yml)

**Theorem 1 of [*Forest covers of triples and four-sets*](../paper.tex#L60-L69).** Let $F$ be a nonempty finite family of triples. Suppose a forest avoiding a point $a$ has an edge inside every triple missing $a$. Then there is a nonempty packing $P\subseteq F$ and a set of at most $2|P|$ pairs meeting every triple that shares a pair with a member of $P$. The cover includes the packed triples themselves. By iteration, $\tau\le2\nu$.

The [public theorem](ApexAudit.lean) quantifies over the original families. Its hypotheses explicitly give the row sizes, the forest condition and the covering property. Its conclusion specifies both the packing and the neighbourhood covered. The proof uses the link analysis of Sections 2–5, direct constructions on two leaves, and a single matching in a larger induced forest. It uses no numerical tables or exhaustive search.

## Consequences

The [earlier formal development](../formal-component/) isolated this reduction as `TriplePrinciple α`. The [proof](ApexClosure.lean) supplies it for an arbitrary type with decidable equality. [ApexResults.lean](ApexResults.lean) now proves the following conclusions under their stated combinatorial hypotheses.

* The pairing and covering assertions for triples hold even when the apex occurs in no row. The empty family is allowed for the covering assertion.
* Corollary 2 gives $\tau\le3\nu$ for four-sets containing forest edges. Corollaries 8 and 9 give the corresponding bounds under the maximal-packing and product hypotheses of the paper. All three applications to tetrahedra include actual partitions satisfying the extremal bound.
* The ordered test in arbitrary rank and the more general prefix test give both the neighbourhood-based cover and the Erdős–Sauer partition. The tests refer to the current family of complete sets. The general decomposition problem and the unrestricted covering conjectures remain open here.

The original proofs and finite programs are preserved. This development proves the theorem by another argument after the link classification. It makes no claim to have formalized the table induction, the auxiliary pairing proof of Section 20A, or the examples in Sections 21–23.

## Reproduce

Use Git, Python 3.10 or later, GNU `sha256sum` and Lean 4.36.0. From the repository root, with `.representatives` absent, run

```sh
git clone --no-checkout https://github.com/Javilop/erdos-719-representatives.git .representatives
git -C .representatives checkout --detach dd2e7332b645d5fe838b8aece04b0dbb34fa1b85
(cd supplements/forest-covers && sha256sum --check SHA256SUMS)
(cd supplements/forest-covers/formal-apex && sha256sum --check SHA256SUMS && sha256sum --check inputs.sha256)
python3 -B -O supplements/forest-covers/formal-apex/witnesses.py
cd .representatives/formal
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Finset.Card Mathlib.Data.Finset.Powerset \
  Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Fin \
  Mathlib.Data.Nat.Choose.Bounds Mathlib.Algebra.Order.Archimedean.Real.Basic \
  Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Max \
  Mathlib.Data.Fintype.Prod Mathlib.Tactic.Linarith
lake env python3 -B -u ../../supplements/forest-covers/formal-apex/verify.py --fresh
```

The [verifier](verify.py) builds 206 project modules in a temporary directory, with one Lean thread and warnings treated as errors. These comprise 92 modules here, 35 [component and forest modules](../formal-component/), 38 [position modules](../../single-positions/formal-positions/) and 41 modules of the [representative proof](https://github.com/Javilop/erdos-719-representatives/tree/dd2e7332b645d5fe838b8aece04b0dbb34fa1b85/formal-full). The [input manifest](inputs.sha256) pins the external source files, the paper, its source, the Lean toolchain and the Lake files. The verifier rejects imports of the older table and turn proofs.

Every one of the 1,208 named theorems, including 550 in this directory, gets an axiom report. Allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. A further 97 altered signatures must fail with type mismatches at the unchanged proof lines. Each test checks the sensitivity of the proof to the statement. A failed proof of an alteration does not establish that the alteration is false. The final step runs `leanchecker -v --fresh ApexAudit`.

The separate [Python check](witnesses.py) substitutes the explicit choices of the note into 76 single-path configurations and 2,426 two-path identifications. It checks row membership, packing, coverage and cost and rejects seven corrupted examples. No output of that script enters Lean.

Javi Lopez directed the work and used OpenAI Codex (GPT-6) for research, proof development, coding, testing and writing. The [source notes](../THIRD-PARTY-NOTICES.md) credit previous results, including the neighbourhood matching test and the link lifting argument. The [software license](../LICENSE) and [article license](../LICENSE-DATA) apply as in the original supplement. The separately checked out proof retains its own [license information](https://github.com/Javilop/erdos-719-representatives/tree/dd2e7332b645d5fe838b8aece04b0dbb34fa1b85).
