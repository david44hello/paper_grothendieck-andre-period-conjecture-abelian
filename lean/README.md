# Weil-polarized orthogonal Hodge projectors, exact equivariant-vanishing centralizer, and semidirect similitude splitting

The [single compared theorem](RegistryChallenge.lean) proves the real Weil-polarized orthogonal Hodge projector construction with unconditional Gram-matrix invertibility, explicit Gram-inverse formula, and exact trace and squared real Frobenius norm (`dim I`), the exact equivalence between centralizing the resulting projectors and membership in `G` under assumed set-theoretic cut-out by equivariant vanishing subspaces, and bidirectional semidirect similitude subgroup splitting (unique modulo `U`) together with unique `1`-cocycle coboundary rigidity, formalizing the pure-algebraic core of [Section 3 (Theorems 3.3 and 3.4(2)–(3)) and Theorem 6.5](https://doi.org/10.5281/zenodo.25154448) (also posted on [Hexagon](https://hexagonmath.org/2612.01686)).

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) explains the bilinear-form, representation-theoretic, and semidirect-group arguments and lists the [37 separate supporting declarations](CLAIM_MAP.tsv). Because Parts 1–2 work over `ℝ`, the comparison excludes complex/Hermitian extension `H_j(u, v) = Q_j(C u, v̄)`, rational descent of `e_j` over `ℚ`, the tensor-power polarization construction on `Sym^j(End(V)^∨)`, the dimension bound `√C(n² + j - 1, j)`, Deligne's archimedean absolute-Hodge invariance, proof of set-theoretic cut-out in degree `≤ D₀(n)` (Theorem 3.1 and Proposition 3.2), low-height entry bounds, integrality, and torsion equations in Theorem 3.4(2)–(3), the quotient dimension argument after the cocycle step in Theorem 6.5, Sections 1–2, 4–7, and Appendix B.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 38 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
