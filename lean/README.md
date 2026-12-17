# The geometric Morton–Silverman conjecture for rational maps — Lean 4

This folder proves in Lean 4 selected algebraic and combinatorial steps of the paper's proof and the final
deductions of §11:

- the cluster estimate behind Lemma 7.2: over any commutative ring, with levels truncated at a level `A`, and
  over formal power series, the bound (14) with the actual orders;
- the local form of (17), with its congruence between points toward the same center, and the selection step in
  the proof of Proposition 8.1;
- the telescoping estimate in (1), the first inequality of (6), the geometric tail in the proof of (8), and the
  count (12);
- in §9, the nonvanishing of the polynomial `Q` under the stated hypotheses, the count of gaps, and the
  derivative identity behind the Möbius flow of Lemma 9.1; in §10, three elementary facts;
- for a rational map of degree `d ≥ 2` over an algebraically closed field, at most `d^i + d^j` solutions of
  `f^i(x) = f^j(x)` (`i < j`), and the second inequality of Theorem A from its first: every set of points whose
  orbits are finite of size at most `T` is finite, of size at most `2 T² d^T`.

The last step of the orbit bound of Theorem A outside the flexible Lattès case, and of Theorem B, are proved
only as deductions from the assertion of §3, which enters as an explicit premise together with stated
properties of the canonical height. The assertion of §3, the other geometric inputs, and Theorems A and B
themselves are not formalized here.

Only Lean's three standard axioms are used. Statements with explicit premises prove implications and do not
establish those premises.

What each result says, and what it takes as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean with `elan`, then run in this folder:

```bash
lake build && lake env lean PrintAxioms.lean
```

Each line printed by the last command reads `... depends on axioms: [propext, Classical.choice, Quot.sound]`
or lists a subset of these three axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
