# The Erdős–Hajnal property for the five-vertex path

There is a constant c > 0 such that every sufficiently large n-vertex graph with no induced five-vertex path has a clique or an independent set of size at least n^c. This formalizes Theorem 1.2 of Nguyen, Scott and Seymour, [Induced subgraph density. VII. The five-vertex path](https://arxiv.org/abs/2312.15333).

Run `lake build` with the pinned Lean toolchain. Challenge.lean specifies the statement from formal-conjectures (Erdős 61, variant p5). Solution.lean deduces it from the polynomial Rödl bound in Erdos61P5/InducedPath5.lean. The induced-density lemmas come from the [earlier BNSS formalization](https://github.com/nyapicom/erdos61-bnss23). See formalization.yaml for provenance and comparator.json for the axiom policy.

Submit a pinned commit through the [Palomar submission form](https://submit.palomar-registry.org/).
