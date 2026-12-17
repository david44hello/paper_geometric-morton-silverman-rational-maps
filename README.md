# The Geometric Morton–Silverman Conjecture Holds for All Rational Maps

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *The Geometric Morton–Silverman Conjecture Holds for All Rational Maps*.

## Summary

We prove geometric uniform boundedness for all rational maps of the projective line. Let `K` be the function field of a complex curve, let `d ≥ 2`, and let `f ∈ K(z)` be non-isotrivial of degree `d`. The total number of preperiodic points `x ∈ ℙ¹(K̄)` for which `K(x)` has gonality at most `D` is bounded solely in terms of `d` and `D`. The map, its curve in moduli, and the base field can all vary. This proves the geometric uniform boundedness conjecture of Ji and Xie in dimension one. More precisely, the sum of the tail length and eventual period of every such point is at most `exp(C_d D)`.

Outside the flexible Lattès locus we also prove a dynamical Lang inequality. Every wandering point `x` with the same gonality constraint satisfies `ĥ_f(x) ≥ d^(−exp(C_d D)) h_mod(f)` for a fixed projective moduli height.

The proof compares a determinant of orbit points and their first derivatives with an ordinary Vandermonde determinant. Non-archimedean expansion forces an excess of vanishing at bad places, measured by the critical height. The resulting interpolation identity would give a rational vector field compatible with an iterate, forcing isotriviality.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/geometric_morton_silverman_rational_maps_v1.pdf` | Frozen `v1` manuscript PDF (12 pages) |
| `paper/geometric_morton_silverman_rational_maps.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`MortonSilverman`, `24` unconditional `PROVED` + `3` conditional `PROVED GIVEN` = `27` mapped declarations across `13` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`24` unconditional `PROVED` + `3` conditional `PROVED GIVEN` = `27` mapped declarations, `0` custom axioms; Section 3 assertion, geometric height/potential estimates, and Theorems A and B themselves kept in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, the estimate (14) of Lemma 7.2 for the determinant of positions and velocities, the local depth count (17) and selection step in the proof of Proposition 8.1, the bound on the number of points of `𝒫_D(f)` in Theorem A given the bound on orbit lengths, the final numerical steps of Theorem B and of the orbit bound in Theorem A outside the flexible Lattès case given the assertion of Section 3 and stated properties of the canonical height, and further elementary steps of Sections 2–10. The assertion of Section 3, the remaining geometric height and potential estimates of Sections 2–6, Lemma 7.1, the isotriviality argument of Lemma 9.1, the flexible Lattès case, and Theorems A and B themselves remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
