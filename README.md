# The Geometric Morton–Silverman Conjecture Holds for All Rational Maps

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/TUIXK.ELOYQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25569170  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25323252  
**Hexagon:** https://hexagonmath.org/2612.04530  

## Summary

We prove geometric uniform boundedness for all rational maps of the projective line. Let K be the function field of a complex curve, let d ≥ 2, and let f ∈ K(z) be non-isotrivial of degree d. The total number of preperiodic points x ∈ ℙ¹(K̄) for which K(x) has gonality at most D is bounded solely in terms of d and D. The map, its curve in moduli and the base field can all vary. This proves the geometric uniform boundedness conjecture of Ji and Xie in dimension one. More precisely, the sum of the tail length and eventual period of every such point is at most exp(C_d D). Outside the flexible Lattès locus we also prove a dynamical Lang inequality. Every wandering point x with the same gonality constraint satisfies ĥ_f(x) ≥ d^(−exp(C_d D)) h_mod(f) for a fixed projective moduli height. The proof compares a determinant of orbit points and their first derivatives with an ordinary Vandermonde determinant. Non-archimedean expansion forces an excess of vanishing at bad places, measured by the critical height. The resulting interpolation identity would give a rational vector field compatible with an iterate, forcing isotriviality.

## Repository Contents

- `paper/geometric_morton_silverman_rational_maps_v2.pdf` — Frozen `v2` manuscript PDF (12 pages).
- `paper/geometric_morton_silverman_rational_maps_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_geometric-morton-silverman-rational-maps/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_geometric-morton-silverman-rational-maps/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_geometric-morton-silverman-rational-maps/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 21 of 27 checked statements are proved unconditionally (support and geometric-tail bounds in Section 4, the power-series derivative, least-weight, cluster-determinant, and evaluation order bounds of Lemma 7.2, discard and local-depth steps of Proposition 8.1, nonvanishing, gap-pigeonhole, and Riccati derivative identities in Section 9, Lattès coefficient, congruence-index, and finite-subgroup bounds in Section 10, and finite-orbit collision and solution-count bounds in Section 11), and 6 (canonical-height telescoping in Section 2, averaging bound 12 in Section 6, the row-selection step of Proposition 8.1, and the preperiodic point count, non-flexible orbit bound, and canonical height lower bound deductions of Theorems A and B in Section 11) are proved from unformalized estimates and conclusions established in this paper (the first estimate of display 1 in Section 2, the main contradiction of Section 3, the depth and average bounds behind display 12 in Section 6, the linear-independence exclusion of Section 8, and the orbit bound of Theorem A) together with canonical-height properties cited from Call and Silverman, 1993 Theorem 1.1 and Proposition 1.2, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Full Theorems A and B, Lemmas 2.1, 6.1, 7.1, and 9.1, Berkovich potential theory, local Lyapunov exponents, moduli-space isotriviality, and flexible Lattès gonality bounds are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:04:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
