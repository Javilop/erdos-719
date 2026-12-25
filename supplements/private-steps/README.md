# Two private steps and covers in ranks at least three

Javi Lopez, 20 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Collection](https://github.com/Javilop/erdos-719)

A row is a k-set. A packing uses each (k−1)-set at most once.
A private step replaces a member of the packing by a row outside
the packing sharing a face with it and with no other member. The
new private rows are computed after each step.

For **k ≥ 3**, suppose a maximum packing exists such that, initially
and after every sequence of one or two private steps, each member
has at least one private replacement. Then

**τ ≤ (k−1)ν**, where τ is the minimum number of faces covering
all rows and ν is the maximum size of a packing.

Theorem 2 permits exceptions. It tests only triples of positions
with at least one original single, connected by contacts among
the original private rows. In particular a positive starting packing
suffices if all components containing a single have at most two
vertices. Section 10 treats the assignment of pairs in rank three.
Section 11 gives savings depending on the assigned directions and the private lists.

The method extends the selections of
[Two private replacements in every rank](https://github.com/Javilop/erdos-719-two-replacements)
and the four-set tables of
[Positive and unique private replacements in packings of four-sets](https://github.com/Javilop/erdos-719/tree/59882ebc84394a590408de77368f2be0e862907a/supplements/positive-radius).
Section 12 exhibits connected examples satisfying the step condition
while admitting a simultaneous change of at most two rows from every
maximum packing to one with an empty position. Proposition 16
shows that such a separation is impossible for the full triangle
family of a graph. For k ≥ 4 the separation in Section 12.1 holds
for complete simplex families with both packing number and number
of rows per packed member arbitrarily large. On those examples the
criterion of [Private squares](https://github.com/Javilop/erdos-719/tree/f36b631d433a1bae0d7265d34756a7a2cb063ee9/supplements/private-squares)
applied to the entire family falls short of the target bound.

## Verification

Run the following commands in this directory.

    sha256sum -c SHA256SUMS
    bash -euo pipefail verify.sh

The ordinary checks require a C++20 compiler, Python 3.10 or later,
Bash, diff and mktemp. Set CXX to the compiler executable if needed.
The verification script builds in a temporary directory and compares
the results with [the recorded output](checks/expected.txt).

The finite parts of the proof are Lemmas 9 and 11.

- [locally.hpp](checks/locally.hpp) generates potential shared rows,
  tests all relevant completions and keeps forced rows. It checks the
  two-step predicate both by counting extensions and by direct search
  over private changes.
- [patterns.hpp](checks/patterns.hpp) verifies all nine forms,
  admissible counts and forced row statements of Table 1, including
  the rank-three applications of Mixed I and Mixed II, and the
  alternatives in Mixed III. It excludes seven other forms.
- [requests.hpp](checks/requests.hpp) tests the two configurations of
  a designated single against all possible simple neighbors and all
  second directions, up to the reductions in Section 6.
- [verify.cpp](checks/verify.cpp) runs the enumerations with one
  positive and five negative controls. One negative control tests the
  erroneous strengthening of Mixed III to require the first alternative.

Two Python programs repeat the finite arguments independently.
[The table check](checks/tables.py) enumerates the packing graph for the
16 local forms. [The direction check](checks/replay.py) generates
neighbors from the representative first and uses the graph of packings
for each local test. It checks all four ranks required by the reductions,
including the two surviving extra directions in rank six.

The following checks accompany the arguments that apply in every rank.

- [options.py](checks/options.py) checks the option contacts and gains
  in Lemmas 5 and 6, and the short choice argument in Lemma 8.
- [one_pair.py](checks/one_pair.py) checks the possible contacts with
  one unpaired option. It includes the rank-four mixed exchange.
- [two_pairs.py](checks/two_pairs.py) checks compatibility of exchanges
  from two different pairs. [centers.py](checks/centers.py) records a
  case in which omitting the center restriction breaks the indicated
  individual repairs.
- [separation.py](checks/separation.py) checks the six-row block and
  reconstructs the complete simplex families from the shadows in
  ranks four through ten.
- [triangles.py](checks/triangles.py) checks the marked-pair examples,
  the opposite requests with equal tips, the separation in rank three
  and the forced triangle closures used in Proposition 16.
- [triple_review.py](checks/triple_review.py) recomputes the mixed cases
  directly in rank three, including the two possible configurations of
  available rows in the argument for a component of two singles.
- [unbounded.py](checks/unbounded.py) tests the new family in Section 12.1,
  including exact shadow reconstruction, positive states through two
  steps in two instances, and the count with private squares.

For an additional verification with Lean 4.34.1 on the path, run

    CHECK_LEAN=1 bash -euo pipefail verify.sh

[TwoSteps.lean](lean/TwoSteps.lean) proves the reachability criterion
for two simultaneous changes used in Lemma 9, for an abstract contact
relation and saturated intermediate states. It also proves the one-step
criterion. The expected axiom dependencies are [recorded separately](checks/axioms.txt).
The [Lean 4.36 proof of Theorems 1 and 2](formal-closure/) covers k = 3
and k ≥ 5 with no restriction on the sizes of private lists or on equal
added points. The [statements](formal-closure/Statements.lean) give the
hypotheses and cover bounds using finite sets and cardinalities. The
[proof guide](formal-closure/GUIDE.md) maps the selection argument,
the finite certificates and the rank-three assignment to Lean.
The [rank-four extension](formal-four/) verifies Section 9 and combines
the results into [Theorems 1 and 2 for every k ≥ 3](formal-four/AllRanks.lean).
It also proves [Theorem 1](formal-four/PositiveRadius.lean),
[Corollary 3](formal-four/PositiveRadius.lean) and [Corollary 4](formal-four/BadSets.lean) of the
[positive-radius paper](../positive-radius/paper.tex).

The separate [Lean 4.36 proof and checks](formal-directions/README.md) formalize the payment and exchange with assigned directions, a pooled payment criterion, and a covering theorem for distinct added points in ranks at least five. The two-step hypothesis does not imply the stricter individual direction budget in rank three. Section 10 uses pooled payments.

The [local change supplement](formal-local/) proves the unequal-tip argument of Section 5 from the two-step tests. It gives covers with exceptions in rank three when the chosen private rows have unequal tips at every relevant contact. In ranks at least five it allows deletion of positions with few directions before applying the local tests to the remaining singles. The [scope table](formal-local/README.md#scope) lists the hypotheses. These proofs cover specific subcases of the article.

Use a clean checkout for the manifest checks. Run any Lean builds in a separate copy to keep generated files outside the checked tree.

To typeset the article, copy paper.tex into a temporary directory
and run pdflatex -halt-on-error paper.tex there three times with
TeX Live. The date and PDF metadata can affect the binary output.

## Authorship and licences

Javi Lopez directed this research with extensive assistance from
OpenAI Codex (GPT-6) in mathematical development, computation,
verification and drafting.

The [article licence](LICENSE-article.md) covers the text.
Code in [formal-directions](formal-directions/), [formal-local](formal-local/), [formal-closure](formal-closure/) and [formal-four](formal-four/) is under [Apache 2.0](formal-directions/LICENSE-APACHE).
The [MIT licence](LICENSE) covers the remaining code, including adaptations
of the positive-radius tests by Javi Lopez.
