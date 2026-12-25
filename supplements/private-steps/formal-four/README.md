# Covering after two private moves in every rank from three

[All ranks](AllRanks.lean) · [Radius two](PositiveRadius.lean) · [Bad subsets](BadSets.lean) · [Expanded signatures](FourAudit.lean) · [Proof guide](GUIDE.md) · [Workflow](../../../.github/workflows/four.yml)

This directory adds the rank-four proof to Javi Lopez's [Two private steps and covers in ranks at least three](../paper.tex). It also proves Theorem 1 and Corollaries 3–4 of [Positive and unique private replacements in packings of four-sets](../../positive-radius/paper.tex). Both papers are dated 20 December 2026. The earlier [Lean development](../formal-closure/) for [x6azcr](https://erdosproblemaday.com/submission/x6azcr) covers triples and ranks from five onwards. This extension supplies the missing rank and verifies the implication noted in the review of [xjaq7q](https://erdosproblemaday.com/submission/xjaq7q).

Let $F$ be any finite family of distinct $k$-sets, $k\ge3$, and $M$ a packing of largest cardinality. A packing uses no $(k-1)$-face twice. A private replacement lies outside the packing and shares a face with just the member being replaced. A positive packing has a private replacement at each member. The family and ground type may be empty.

| Declaration in `PrivateCover.Submission` | Hypothesis on the chosen packing | Conclusion |
|---|---|---|
| [`global_all`](AllRanks.lean) | Every packing reached from $M$ by zero, one or two private replacements is positive. Private lists are recomputed after the first move. | $\tau\le(k-1)\lvert M\rvert$ |
| [`local_all`](AllRanks.lean) | All initially empty positions lie in $D\subseteq M$. Run the private-step test on each connected triple of original positions outside $D$ containing an original single, in its induced family. | $\tau\le(k-1)\lvert M\rvert+\lvert D\rvert$ |
| [`four_steps`](AllRanks.lean) | Global private-step hypothesis at $k=4$ | At most $3\lvert M\rvert$ triples |
| [`four_radius`](PositiveRadius.lean) | At $k=4$, every maximum $N$ with $\lvert M\setminus N\rvert\le2$ is positive, including $M$. | At most $3\lvert M\rvert$ triples |
| [`four_empty`](PositiveRadius.lean) | No such triple cover exists. | A maximum $N$ within two changes has an empty position. |
| [`radius_iff`](BadSets.lean) | Any $k$ and any maximum $M$ | Radius-two positivity is equivalent to passing all tests on one, two or three positions. |
| [`four_bad`](BadSets.lean) | At $k=4$, $D\subseteq M$ meets every failing test of size at most three. | At most $3\lvert M\rvert+\lvert D\rvert$ triples |

Here $\tau$ is the least cover size. Each bound exhibits an actual finite set of faces with inclusion proved for every row of $F$. [`checkRadius`](FourAudit.lean#L42-L49) expands the hypothesis to cardinalities and quantifiers over finite sets. [`packing`](../formal-closure/Statements.lean) is pairwise avoidance. The private-step and radius-two tests differ because simultaneous substitutions need not decompose into two private moves.

The hypotheses are part of the results. The unrestricted Erdős–Sauer problem remains outside this development. This directory also leaves aside the sharper bound under universal uniqueness in Theorem 2 of the positive-radius paper, its equality examples and its extra savings for rich positions.

## Reproduce the checks

Use a clean checkout, Python 3.10 or later, Git, Lake and Lean 4.36.0. Begin in `supplements/private-steps/formal-four`. The sibling [formal-local](../formal-local/) supplies the Lake project, lock file and pinned [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) revision.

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
lake env python3 -u -B ../formal-four/verify.py --fresh
```

On macOS use `shasum -a 256 -c` for each manifest. Lake stores dependencies under `formal-local`. The verification script compiles into a fresh temporary directory and removes it on exit. Omitting `--fresh` skips only the last kernel replay.

The [separate rank-four workflow](../../../.github/workflows/four.yml) records the exact revision and uploads the log. It preserves the [earlier workflow](../../../.github/workflows/closure.yml).

- [`verify.py`](verify.py) follows all imports of `FourAudit`. All 136 project modules, including 14 new ones, must compile with warnings treated as errors.
- [`FourAudit.lean`](FourAudit.lean) checks 15 additional theorem signatures. Three explicit corruptions of the A-triangle certificate must return `false` by kernel computation. The script also perturbs 57 signatures one at a time and requires one type error on the proof line of each.
- All 1,062 public theorem declarations must produce a `#print axioms` report. The allow-list is `propext`, `Classical.choice` and `Quot.sound`. A source scan rejects proof holes, extra axiom declarations and native decision procedures.
- `leanchecker -v --fresh FourAudit` independently replays the declarations. The earlier 122 modules and their five malformed-certificate tests remain in the dependency graph.

Javi Lopez directed the mathematical work. OpenAI Codex (GPT-6) assisted with formalization and verification. Code is under [Apache 2.0](../formal-directions/LICENSE-APACHE).
