# A shadow bound and short contact cycles

Javi Lopez, 19 December 2026

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Parent repository](https://github.com/Javilop/erdos-719)

A packing consists of four-sets with no common triple between any two.
A private member outside a packing meets just one packing member in
a triple. Assume the family is nonempty and no maximum packing has
a private member. Let two maximum packings of size ν have h members
in common. Suppose their contact graph on the symmetric difference
consists of cycles of lengths 4, 6 or 8. These cycles can have empty
intersection.

Theorem 1 gives **τ ≤ 3ν + h − g(h)** for the minimum number of covering
triples, with g(0) = 1, g(1) = g(2) = 2 and g(h) = 3 for h ≥ 3. Thus
the factor three in the conjecture of Aharoni and Zerbib holds for
h ≤ 3, strictly for h ≤ 1. Section 5 also saves one eighth of the
number of unused free faces, rounded up, in place of g(h) whenever
this is better.

Section 6 gives a sufficient local condition for two given packings
of equal positive size m, with m replacing ν in the bound. On every
cycle choose all even or all odd positions and keep all common members.
Every member outside the union of the two packings must have at least
two contacts in every such choice. The condition and the cover search
in Section 15 take polynomial time given the two packings.

[Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9d67d41e9e3e54498f6e611d092bc4e3291a7856/docs/erdos-sauer-research.md)
use matching pairs for the decomposition bound at multiplicity two.
Theorem 2 gives a separate estimate in any rank when each facet lies
in at most two members, with a sharp correction for odd saturated
components. Proposition 3 is a test with arbitrary equal-sized packings.
Proposition 5 gives an alternative allowing paired positions under a
local contact condition. These statements give partial results
on the packing and covering conjecture and Erdős Problem 719.

## Verification

Run the following commands in this directory.

```sh
sha256sum -c SHA256SUMS
bash -euo pipefail verify.sh
```

The regular check requires Python 3, Bash and diff. No third-party
packages, network access, LaTeX or Lean are needed. It compares all
generated output with [expected.txt](checks/expected.txt) and the
finite table [cycles.tsv](checks/cycles.tsv).

With Lean 4.34.1 on the path, the following command also checks 15
proofs and their declared axiom dependencies.

```sh
CHECK_LEAN=1 bash -euo pipefail verify.sh
```

[Bounds.lean](checks/Bounds.lean) uses the default prelude. It proves
the boundary lower bound given the subfacet incidences, the matching
inequality from the Tutte–Berge counts, the shadow calculation, contact
balance, parity of the number of six-cycles and the cost with unused
faces. Further proofs cover numerical steps for the witness counts,
capacities, availability outside a fixed pair, equality in the matching
bound, the five-witness argument, the final two-pair count and the
number of omissions to search. The translation to the numerical inputs,
the graph and set arguments and the finite enumeration are separate.

To rebuild the PDF, copy `paper.tex` to a temporary directory and run
`pdflatex -halt-on-error paper.tex` twice there with TeX Live. The date
and PDF metadata can affect the binary output.

## Finite proof for Lemma 4

- [circuits.py](checks/circuits.py) starts with the path 0123, 1234,
  2345. It extends by changing one point and checks that the graph of
  contacts is an induced cycle.
- [intervals.py](checks/intervals.py) builds point incidence patterns
  by partitioning the entrances and exits around a cycle. It uses no
  prescribed initial path.
- [check_cycles.py](checks/check_cycles.py) compares the full outputs
  before taking rotations and reflections. There are 1, 17 and 889
  patterns at fixed positions, up to renaming the points. Each passes
  the common local tests in `check_cycle`. Taking dihedral symmetry
  gives 1, 6 and 85 types. The table stores one row per type.

In the table, each decimal mask in `point_masks` represents a point.
Bit i gives its occurrence at position i, starting at bit zero. Repeated
masks represent distinct points. The next columns count candidates
with one or two contacts in each option and count free faces used by
no candidate. `loop_lengths` records the cycle components of the graph
on candidates with one contact per option. The last column gives the
cases in Lemma 4 for length six. A dash denotes an empty list or a
case that does not apply.

## Additional local checks for Theorem 1

- [savings.py](checks/savings.py) tests the local counts of Section 7
  on all 907 patterns at fixed positions. To check Sections 8 and 9 it
  examines 14,347 choices of a pair inside a purchased contact. The
  481 positive cases require 1,136 edges altogether. It finds each
  list and verifies the face labels, endpoints and capacities.
- [pair_charges.py](checks/pair_charges.py) verifies inequality (3) of
  Section 14. It allows two additional points for the pair that need
  not occur in a purchased contact. The test visits 41,770 choices,
  of which 318 are restricted, and checks 5,868 outside triples.

## Constructing covers

[sharper.py](checks/sharper.py) implements the search in Section 15.
Use `short_bound(family, first, second)` with sets of `frozenset`
objects on integer points. The function checks the local hypotheses
and returns a verified cover and its upper bound. It tries up to
three omissions, testing the required extension of a matching after
each proposed set of omissions.

[cover.py](checks/cover.py) uses sets of distinct members represented by
`frozenset` objects with integer point names.

- `shadow_cover(family)` returns a cover and the number of odd saturated
  components. It rejects a facet occurring more than twice.
- `two_packings(family, first, second, prepay=())` implements Proposition 3
  and returns a cover and the integer part of the bound. The two
  packings are sets. Prepayments are triples belonging to one packing
  shadow but absent from the other. The program checks the remaining
  contact counts and multiplicities.
- `alternative(family, cycles, singles=(), pairs=(), pair_faces=None)`
  accepts cycles in cyclic order, individual members and pairs of
  members. Use lists or tuples for these three inputs. A set of
  prescribed pair payments is optional. The result is a tag and a
  witness, either a larger packing, a product with one more paired
  position or a cover. If an attempted improvement is blocked by a
  paired contact outside the hypothesis, the function raises an error.
  Every returned witness is checked on the actual family.

[pairing.py](checks/pairing.py) implements maximum graph matching by
augmenting paths and odd-cycle contraction. The check compares it with
an independent exact recurrence on all 32,768 simple graphs on six
vertices. The proof uses the maximum matching theorem independently of
this implementation.

## Examples and controls

[sharper.py](checks/sharper.py) starts from all four-sets of six points.
Each of the six initial purchases in Section 15 has a witness. The
program checks this example with 0, 1, 2, 3 and 6 extra common members
on fresh points. It also checks the singleton case and rejects a
packing pair that fails the local hypothesis.

[examples.py](checks/examples.py) checks saturated simplices in ranks
2 through 12. It constructs the 27 tetrahedra of Section 17, verifies the
optimum product (9, 0), checks the alternating maximum packings and
builds the cover with 23 faces including five in the odd component.
For the chain of Sections 18 and 19 it verifies closure under tetrahedra,
independence and the cover at lengths 1, 2, 3 and 8. At lengths up to
three it also computes the optimum product by exact branching.

The ten-cycle example has an optimum product (13, 0). Four uncovered
members contain 245. The multiplicity test must fail until that face
is prepaid. Further controls test a packing increase, a product
improvement and rejection of an unresolved contact with a pair, then
the result of changing the prescribed faces.

## Authorship and licences

Javi Lopez directed this research and used OpenAI Codex (GPT-6)
extensively in developing and checking the mathematical arguments,
preparing the manuscript and writing the verification code.

The [article licence](LICENSE-article.md) covers the manuscript.
The [MIT licence](LICENSE) covers the verification code.
