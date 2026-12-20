# One private step and face covers

Javi Lopez, 20 December 2026

[Article](paper.pdf) · [LaTeX source](paper.tex) · [Research collection](https://github.com/Javilop/erdos-719)

A packing in a family of k-sets uses each face of size k−1 at most
once. A step replaces one packed set by a different member of the
family, leaving a packing of the same size. A packing is positive if
every member admits such a replacement.

**For k = 3, k = 4 or k ≥ 15, suppose some maximum packing is positive
and remains positive after every one step. Then τ ≤ (k−1)ν.**
Here τ is the minimum number of faces covering the family and ν is
the maximum packing size. The family can have any finite size and
there is no bound on the number of sets containing a given face.

For the family of all complete k-vertex simplices of a
(k−1)-uniform hypergraph this gives the Erdős–Sauer decomposition
bound under the stated hypothesis. Parts A and B give complete
simplex families that pass the one-step test but fail the earlier
[two-step test](https://github.com/Javilop/erdos-719/tree/71448ccb450afc36711b3a05348d785cbe43eb39/supplements/private-steps).
Part B also strengthens the condition on four-sets in
[Positive and unique private replacements](https://github.com/Javilop/erdos-719/tree/59882ebc84394a590408de77368f2be0e862907a/supplements/positive-radius).

The guide on page 2 describes a local version. It tests connected
triples of positions containing at least one position with a unique
private replacement. One extra face per position in a set meeting all
failing triples and containing all initially empty positions suffices.
In rank four there is a further saving of two faces for each remaining
position with at least three private replacements on one face.

## Reproducing the finite parts of the proofs

Run these commands from this directory.

    sha256sum -c SHA256SUMS
    bash -euo pipefail verify.sh

The ordinary run needs Bash, Python 3.10 or later with assertions
enabled, a C++20 compiler, mktemp and diff. Set CXX if necessary.
The script compiles into a temporary directory, runs the checks
in sequence and compares the output with the recorded results.

- **Part A, triples.** [The enumeration](three/checks/requests.py) and
  [a second implementation](three/checks/triple_single.py) check
  the fifteen overlap entries. [The exchange tests](three/checks/exchanges.py)
  check the remaining local configurations.
  [The separation example](three/checks/separation.py) enumerates
  maximum packings in a graph on seven vertices.
- **Part B, four-sets.** [The first computation](four/checks/verify.cpp)
  checks the local lists and simultaneous assignments.
  [A separate computation](four/alternate/) exports the designated
  choices, regenerates the orbits and tries packings made from
  compatible subsets of shared rows. Both check 18,256,728 overlap
  assignments and leave zero final obstructions. [The scripts](four/checks/)
  also check the purchases, directions and example.
- **Part C, large ranks.** [The C++ table](large/checks/local.cpp)
  and [the Python check](large/checks/large_review.py) enumerate 710
  local forms, of which 132 survive. [The other calculations](large/checks/)
  check exchange coordinates, charges, and
  [exact rational bounds](large/checks/probabilities.py). The text
  proves the estimates for all k ≥ 15.

For an additional pass with a compiler supporting the undefined
behavior sanitizer, run

    SANITIZE=1 bash -euo pipefail verify.sh

With Lean 4.34.1 on PATH, the following also checks the
[seven-vertex example](three/lean/Separation.lean) and
[one local repair](large/lean/Repair.lean) with one thread.

    CHECK_LEAN=1 bash -euo pipefail verify.sh

The Lean files cover these two calculations. The general theorems
and the reductions to the finite checks are proved in the article.

## Attribution and licensing

Javi Lopez directed this research with extensive assistance from
OpenAI Codex (GPT-6) in mathematical development, computation,
checking and drafting. The article, source text, test inputs and
recorded outputs are covered by [CC BY 4.0](LICENSE-article.md).
The software is covered by the [MIT license](LICENSE).
