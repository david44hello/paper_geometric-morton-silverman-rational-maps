# What to read

This folder proves in Lean 4 selected algebraic and combinatorial steps of the paper *The geometric
Morton–Silverman conjecture for rational maps* and the deductions of its §11, under the hypotheses stated
with each result. Each result is listed with its place in the paper in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The
statements are in `MortonSilverman/Paper/Statements.lean`; the definitions they use are in
`MortonSilverman/Defs.lean`:

- `RatMapP1 k`: a rational map of the projective line over a field `k`, given by two binary forms of one
  degree with no common zero other than the origin, and its action on Lean's projective line
  `ℙ k (Fin 2 → k)`;
- `orbit f x`: the forward orbit `{f^i(x) : i ≥ 0}`;
- for points `w_1, …, w_n` of a commutative ring and an element `π`: the classes of indices whose points agree
  modulo `π^a` (`levelClasses`), the cluster weight `∑_a ∑_U ⌊n_U²/4⌋` over the levels `1 ≤ a ≤ A`
  (`clusterWeight`), the number of levels `1 ≤ a ≤ A` at which two points agree (`levelDepth`, the paper's
  common length `λ_v` in an integral chart, truncated at `A`), and the paper's `B_v(I)` truncated at `A`
  (`clusterSize`).

## What is taken as given

No axiom beyond Lean's three standard axioms is used, and no cited result enters as an axiom. Two rows of §11
are implications stated for an arbitrary real function `ĥ` (standing for the canonical height) and take
explicit premises:

- `sec11_orbit_lt_of_sec3` takes as premises `hsec3`, the conclusion of the assertion of §3 of the paper (the
  impossibility of (3)) for the given point; `hzero`, that `ĥ` vanishes along the orbit of the point; and
  `hfin`, that this orbit is finite.
- `sec11_theoremB_of_sec3` takes as premises `hsec3`, the consequence of the assertion of §3 once the first `N`
  iterates of a wandering point are known to be distinct; and `hequiv`, that `ĥ(f(y)) = d ĥ(y)`.

The assertion of §3 is the heart of the paper (§§3–9) and is not formalized here. For the canonical height,
`hequiv` and `hzero` are G. S. Call and J. H. Silverman, *Canonical heights on varieties with morphisms*,
Compositio Mathematica 89 (1993), Theorem 1.1(ii) and Example 3 (pp. 166–167) for the functional equation,
and Proposition 1.2(4) (p. 169) for the vanishing at preperiodic points. The row `sec2_eq1_telescoping`
constructs the height as the limit `lim d^{-n} h(f^n(x))` from the first estimate of (1) and proves both
properties for it; the first estimate of (1) itself is not formalized here.

The second inequality of Theorem A is proved (`theoremA_count_of_orbit_bound`) for every set of points whose
orbits are finite of size at most `T`; that the points of `𝒫_D(f)` have such orbits is the first inequality
of Theorem A, which is not formalized here.

## What is proved

Every declaration in `Paper/Statements.lean` is proved. Only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) are used. Statements with explicit premises prove implications and do not
establish those premises.

- **Lemma 7.2 (§7).** For points `(w_r, y_r)` of any commutative ring whose congruences modulo `π^a` in `w`
  also hold in `y`, and any polynomials of degree at most one in `y`, with the levels truncated at `A`: the
  power `π^K`, `K = ∑_{1≤a≤A} ∑_U ⌊n_U²/4⌋`, divides the evaluation determinant (`cluster_det_dvd`), and
  `12 K ≥ 6 ∑_{i<j} λ_A(z_i, z_j) + 2 B_A(I)` (`lemma_7_2`). Over formal power series with the paper's velocities
  `y = π dw/dπ`, distinct `w_i` and a nonzero determinant, with the actual orders:
  `ord Δ ≥ ½ ∑_{i<j} ord(w_i − w_j) + ⅙ B(I)` (`lemma_7_2_series`), where `B(I)` is taken at a level beyond which
  it no longer changes. Also proved: the operator `π d/dπ` keeps divisibility by `π^a`, the rescaled velocity
  is `a W + π W'`, any `n` distinct monomials `W^i Y^j` (`j ≤ 1`) have total weight at least `⌊n²/4⌋`, the `n`
  least weights sum to `⌊n²/4⌋`, and the excess of `⌊n²/4⌋` over `n(n−1)/4`.
- **Proposition 8.1 (§8).** The local form of (17): if `n` depths `W_i ≤ A` point toward `b` centers and two
  points toward the same center agree modulo `π` to the smaller integer part of their depths, then
  `∑_i W_i ≤ B_A(I) + A b + n` (`sec8_eq17_local`). The selection step: for a symmetric compatibility relation,
  if no `l` mutually compatible remaining rows are linearly independent in a space of dimension `l` and each
  remaining index has at most `m` incompatible neighbours, one nonzero linear functional vanishes on all but at
  most `(l − 1) m` of the remaining rows (`sec8_selection`); and the count of discarded indices
  (`sec8_discard_count`).
- **Theorem A, count (§11).** For a rational map of degree `d ≥ 2` over an algebraically closed field and
  `i < j`, the equation `f^i(x) = f^j(x)` has finitely many solutions, at most `d^i + d^j`
  (`sec11_card_solutions_le`); a finite orbit of size at most `T` has `f^i(x) = f^j(x)` for some
  `0 ≤ i < j ≤ T`; for `d ≥ 1`, `∑_{0≤i<j≤T} (d^i + d^j) ≤ 2 T² d^T`; hence every set of points with orbits
  finite of size at most `T` is finite, of size at most `2 T² d^T`.
- **Deductions of §11 from §3.** The last step of the orbit bound of Theorem A outside the flexible Lattès case:
  with the premises above, the orbit has size less than `N` (`sec11_orbit_lt_of_sec3`). Theorem B: for `d ≥ 2`,
  `N ≥ 1`, `h_mod > 0` and the premises above, `h_mod / (N d^{N−1}) < ĥ(x)` and `d^{−e} h_mod ≤ ĥ(x)` whenever
  `e ≥ N − 1 + log_d N` (`sec11_theoremB_of_sec3`).
- **The other steps.** (1), second estimate: for `d > 1`, from `|h(f(y)) − d h(y)| ≤ C` the limit exists with
  error at most `C/((d − 1) d^n)`, satisfies the functional equation and vanishes along finite orbits; (6), first
  inequality; every finite partial sum of the geometric tail in the proof of (8), for `d > 1`, `R ≥ 0`, `N ≥ 1`
  and `d^{j₀} ≥ N`; (12) with `η = c/(16d)`, for `d ≥ 1`, `k H > 0` and `0 < c ≤ 1`; in §9, that `Q` is nonzero
  when `P` and `Q` are not both zero, `deg P ≤ M` and more than `M` distinct points satisfy the relation, and
  that omitting the roots of `Q` loses at most `M − 2` indices when `deg Q ≤ M − 2`; the count of gaps; and the
  derivative identity `(u/v)' = a + b (u/v) + c (u/v)²` at a point where `v ≠ 0`, given
  `(u, v)' = ((b/2) u + a v, −c u − (b/2) v)` there, behind the Möbius flow in the proof of Lemma 9.1; in §10,
  that `2(a^n ∓ a^m) ≠ 0` for an integer `a` with `|a| ≥ 2` and `n > m`, that
  `½ r² ∏_{p∣r}(1 − p^{−2}) ≥ r²/4`, and that in an abelian group a point of order `r` and a point `Q` with
  `[2]Q = 0` generate a finite group of order at most `2r`.

## Where a Lean proof takes another route

- `cluster_det_dvd` holds over any commutative ring: the digits `w = b + π W` are chosen from the finest level
  back to the root, so no cancellation of `π` is needed. The paper works over `ℂ[[π]]`.
- `sec11_card_solutions_le` dehomogenizes the iterated lifts at `(X, 1)` and treats the point at infinity by
  their leading coefficients; the paper compares the degrees `d^i ≠ d^j` of the two maps.
- `sec10_index_lower` gives the explicit constant `1/4` in the paper's `≫ r²`: the product over the prime
  factors of `r` is at least `∏_{n=2}^{r} (1 − 1/n²) = (r + 1)/(2r)`.

## What is not formalized

Theorems A and B as printed, the assertion of §3, Lemma 2.1 and the first and third estimates of (1), the
genus bound (5), the local potential theory of §4 ((7) and (8) beyond the geometric tail), the energy
estimates (9) and (10) of §5, Lemma 6.1, Lemma 7.1, identity (18) and the isotriviality argument of Lemma 9.1,
and the flexible Lattès case of §10 beyond the facts listed above. They rest on canonical heights of rational
maps over function fields of complex curves, the Berkovich projective line, the gonality and genus of curves,
the moduli space of rational maps, Lattès maps and the gonality of modular curves. These geometric inputs are
not formalized here.

## How the release was checked

All checks ran with Lean and Mathlib v4.35.0 on a fresh clone, on Lean and comparator files identical by
SHA-256 to those of this release.

- **Build.** `lake build && lake env lean PrintAxioms.lean` from an empty project exits 0; each of the 27 results
  depends only on `propext`, `Classical.choice` and `Quot.sound`.
- **Kernel checks.** Lean's kernel replayed every module that declares results. The full declaration export of
  the library was accepted by all seven checker runs: Lean's kernel in default and paranoid mode, Lean4Lean,
  con-leche, con-ron, the NanoDa bundled with `lake comparator`, and NanoDa 0.4.32.
- **`lake comparator`.** The standard run (with the bundled NanoDa) and the `--paranoid` run passed for all 27
  statements of `comparator/Challenge.lean`, and so did a run with NanoDa 0.4.32 in place of the bundled NanoDa.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
