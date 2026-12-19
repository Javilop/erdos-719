# Sources and scope of reuse

The bibliography of [paper.pdf](paper.pdf) identifies the mathematical sources.

- [Erdős, Section IV.3](https://users.renyi.hu/~p_erdos/1981-16.pdf#page=8) records the decomposition problem with Sauer. The conjecture for arbitrary families of triples appears in [Aharoni and Zerbib, Conjecture 1.2](https://arxiv.org/abs/1611.07497).
- [Puleo, Theorem 1.2](https://arxiv.org/abs/1308.2211) proves the maximum-average-degree threshold below seven for the family of all triangles in a graph. Its reducible sets, weak König–Egerváry graphs, low-degree analysis and discharging strategy motivate this proof. Proposition 5.2 is the counterpart of Lemma 2 in that setting. The argument here uses the actual triples through each point and includes the finite checks of Sections 6–9 and 12–13.
- [Kandasamy, Lemma 2.5](https://arxiv.org/abs/2610.15269) gives the analogous interval verification for fixed packings and covers in a range of graphs. Sections 9 and 13 use intervals of triple families in a neighbourhood. Kandasamy proves the graph conjecture for maximum degree at most ten.
- [Tsujimura, Theorem 1.1](https://arxiv.org/abs/2611.11128) gives a higher threshold under separate restrictions on triangle overlap.
- [Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md) give the passage from one rank to the next by a link, packing and cover. Section 19 uses the neighbourhood version with ordered prefixes.
- Javi Lopez, [Pair covers of triples and triple covers of four-sets](https://github.com/Javilop/erdos-719-link-covers/tree/6929656f4423321bcf5b69bb7e81b2a28060f6a1), studies link reductions and bounds by packing size. His [Tight families of four-sets and the bound through twenty-nine](https://github.com/Javilop/erdos-719-tight-families/tree/08dab950350e33a88115d428701059229bbee3c3), Sections 22 and 28, gives the neighbourhood matching test and the strict expansion condition. Section 2 reproves these ingredients.

The programs, certificates and reports were prepared for this supplement. No external data sets or third-party source files are bundled. Python, Lean and TeX are separate tools with their own licenses.
