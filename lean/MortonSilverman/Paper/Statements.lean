-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilverman.Defs
public import MortonSilverman.Proofs.ClusterDet.Series
public import MortonSilverman.Proofs.Elementary
public import MortonSilverman.Proofs.LogDerivative
public import MortonSilverman.Proofs.RatMapCount
public import MortonSilverman.Proofs.Selection
public import MortonSilverman.Proofs.Counting
public import MortonSilverman.Proofs.HeightLimit
public import MortonSilverman.Proofs.ClusterDet.Depth
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Paper statements for "The geometric Morton–Silverman conjecture for rational maps"

One declaration per formalized claim, named by the section of the paper.

Theorems A and B as printed rest on canonical heights of rational maps over function fields of
complex curves, the Berkovich projective line, gonality of curves and the moduli space of
rational maps; they are not formalized here. The rows below are the paper's algebraic and
combinatorial steps (§§4, 6–10) and the final deductions of §11, stated as abstract implications
for a function `ĥ`: the consequence of the in-paper assertion of §3 (the impossibility of (3)),
the vanishing of canonical heights along preperiodic orbits and the functional equation
`ĥ(f y) = d ĥ(y)` [Call–Silverman] enter only as explicit premises (`hsec3`, `hzero`, `hequiv`)
of the statements that use them.
-/

@[expose] public section

namespace MortonSilverman

open scoped LinearAlgebra.Projectivization Classical PowerSeries

/-! ## §2 -/

/-- Paper (1), second estimate (telescoping): if `|h(f y) - d h(y)| ≤ C` for all `y` (the first
estimate of (1), with `C` in place of `C H`), then `ĥ(x) = lim d^{-n} h(f^n x)` exists,
`|d^{-n} h(f^n x) - ĥ(x)| ≤ C / ((d - 1) d^n)`, `ĥ(f x) = d ĥ(x)`, and `ĥ` vanishes along every
finite orbit. -/
theorem sec2_eq1_telescoping {Y : Type*} (f : Y → Y) (h : Y → ℝ) (d C : ℝ) (hd : 1 < d)
    (hstep : ∀ y, |h (f y) - d * h y| ≤ C) :
    ∃ H : Y → ℝ,
      (∀ x, Filter.Tendsto (fun n : ℕ => h (f^[n] x) / d ^ n) Filter.atTop (nhds (H x))) ∧
      (∀ x (n : ℕ), |h (f^[n] x) / d ^ n - H x| ≤ C / ((d - 1) * d ^ n)) ∧
      (∀ x, H (f x) = d * H x) ∧
      (∀ x, (orbit f x).Finite → ∀ i, H (f^[i] x) = 0) :=
  height_limit_of_step f h d C hd hstep

/-! ## §4 -/

/-- Paper (6), first inequality: `|S| ≤ ∑_v R_v` for nonnegative integers `R_v`,
`S = {v : R_v > 0}`. -/
theorem sec4_eq6 {ι : Type*} (s : Finset ι) (R : ι → ℕ) :
    (s.filter fun v => 0 < R v).card ≤ ∑ v ∈ s, R v :=
  sec4_eq6_proved s R

/-- Paper §4, proof of (8), last sentence: the geometric tail
`∑_{j ≥ ⌈log_d N⌉} d^{-j-1} R_v ≤ R_v / ((d-1) N)` (every partial sum; `d ^ j₀ ≥ N` holds for
`j₀ = ⌈log_d N⌉`). -/
theorem sec4_eq8_tail (d R : ℝ) (hd : 1 < d) (hR : 0 ≤ R) (N j₀ : ℕ) (hN : 1 ≤ N)
    (hj₀ : (N : ℝ) ≤ d ^ j₀) (J : ℕ) :
    ∑ j ∈ Finset.Ico j₀ J, (d ^ (j + 1))⁻¹ * R ≤ R / ((d - 1) * N) :=
  sec4_eq8_tail_proved d R hd hR N j₀ hN hj₀ J

/-! ## §6 -/

/-- Paper (12) and its derivation: if `0 ≤ W(z_i) ≤ 4dkH` and the average of the `W(z_i)` is at
least `(c/2) k H` with `0 < c ≤ 1`, then with `η = c / (16 d)` at least `η N` indices satisfy
`W(z_i) ≥ η k H`. -/
theorem sec6_eq12 {N : ℕ} (W : Fin N → ℝ) (d k H c : ℝ) (hd : 1 ≤ d) (hkH : 0 < k * H)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∀ i, W i ≤ 4 * d * k * H)
    (havg : c / 2 * k * H ≤ (1 / (N : ℝ)) * ∑ i, W i) :
    c / (16 * d) * N ≤ ((Finset.univ.filter fun i => c / (16 * d) * k * H ≤ W i).card : ℝ) :=
  sec6_eq12_proved W d k H c hd hkH hc0 hc1 hW0 hW1 havg

/-! ## §7 -/

/-- Paper §7, proof of Lemma 7.2: if `w_i - w_j` has order at least `a` then so does
`y_i - y_j`, by the operator `π d/dπ`. -/
theorem sec7_derivative_dvd {R : Type*} [CommRing R] (a : ℕ) (f : PowerSeries R)
    (h : PowerSeries.X ^ a ∣ f) : PowerSeries.X ^ a ∣ PowerSeries.X * d⁄dX f :=
  sec7_derivative_dvd_proved a f h

/-- Paper §7, proof of Lemma 7.2: after removing the common terms below degree `a` and dividing
by `π ^ a`, the new coordinates satisfy `Y = a W + π W'`. -/
theorem sec7_rescaled_velocity {R : Type*} [CommRing R] (a : ℕ) (W : PowerSeries R) :
    PowerSeries.X * d⁄dX (PowerSeries.X ^ a * W) =
      PowerSeries.X ^ a * ((a : PowerSeries R) * W + PowerSeries.X * d⁄dX W) :=
  sec7_rescaled_velocity_proved a W

/-- Paper §7: the sum of the `n` least weights in `0, 1, 1, 2, 2, …` is `⌊n² / 4⌋`. -/
theorem sec7_least_weights_sum (n : ℕ) : ∑ m ∈ Finset.range n, (m + 1) / 2 = n ^ 2 / 4 :=
  sec7_least_weights_sum_proved n

/-- Paper §7: any `n` distinct monomials `W^i Y^j` with `j ≤ 1` have total weight `∑ (i + j)`
at least `⌊n² / 4⌋`. -/
theorem sec7_least_weights_le (S : Finset (ℕ × ℕ)) (hS : ∀ m ∈ S, m.2 ≤ 1) :
    S.card ^ 2 / 4 ≤ ∑ m ∈ S, (m.1 + m.2) :=
  sec7_least_weights_le_proved S hS

/-- Paper §7, end of the proof of Lemma 7.2: the excess of `⌊n²/4⌋` over `n(n-1)/4` is `n/4` for
even `n`, `(n-1)/4` for odd `n`, and at least `n/6` for `n ≥ 2`. -/
theorem sec7_excess (n : ℕ) :
    (Even n → ((n ^ 2 / 4 : ℕ) : ℚ) - (n : ℚ) * ((n : ℚ) - 1) / 4 = (n : ℚ) / 4) ∧
    (Odd n → ((n ^ 2 / 4 : ℕ) : ℚ) - (n : ℚ) * ((n : ℚ) - 1) / 4 = ((n : ℚ) - 1) / 4) ∧
    (2 ≤ n → (n : ℚ) / 6 ≤ ((n ^ 2 / 4 : ℕ) : ℚ) - (n : ℚ) * ((n : ℚ) - 1) / 4) :=
  sec7_excess_proved n

/-- Paper §7, proof of Lemma 7.2 (the estimate by clusters): for points `(w_r, y_r)` of a
commutative ring whose congruences modulo `π ^ a` in `w` also hold in `y`, and polynomials of
degree at most one in `y`, `π` to the power `∑_a ∑_U ⌊n_U² / 4⌋` divides the evaluation
determinant. -/
theorem cluster_det_dvd {R : Type*} [CommRing R] (π : R) {n : ℕ} (w y : Fin n → R)
    (hwy : ∀ (a : ℕ) (r s : Fin n), π ^ a ∣ w r - w s → π ^ a ∣ y r - y s)
    (p : Fin n → MvPolynomial (Fin 2) R) (hp : ∀ s, ∀ m ∈ (p s).support, m 1 ≤ 1) (A : ℕ) :
    π ^ clusterWeight π w A ∣
      (Matrix.of fun r s => MvPolynomial.eval ![w r, y r] (p s)).det :=
  cluster_det_dvd_proved π w y hwy p hp A

/-- Paper Lemma 7.2, (14): `ord Δ ≥ ½ ∑_{i<j} λ(z_i, z_j) + ⅙ B(I)`, in the form: `π ^ K` divides
the determinant for a `K` with `12 K ≥ 6 ∑_{i<j} λ + 2 B` (levels truncated at `A`). -/
theorem lemma_7_2 {R : Type*} [CommRing R] (π : R) {n : ℕ} (w y : Fin n → R)
    (hwy : ∀ (a : ℕ) (r s : Fin n), π ^ a ∣ w r - w s → π ^ a ∣ y r - y s)
    (p : Fin n → MvPolynomial (Fin 2) R) (hp : ∀ s, ∀ m ∈ (p s).support, m 1 ≤ 1) (A : ℕ) :
    π ^ clusterWeight π w A ∣
        (Matrix.of fun r s => MvPolynomial.eval ![w r, y r] (p s)).det ∧
      6 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), levelDepth π w A i j) +
          2 * clusterSize π w A ≤ 12 * clusterWeight π w A :=
  lemma_7_2_proved π w y hwy p hp A

/-- Paper Lemma 7.2, (14), over formal power series in a local parameter `π = X` with the paper's
velocities `y_i = π dw_i/dπ`: for distinct `w_i` and a nonzero determinant `Δ`,
`12 ord Δ ≥ 6 ∑_{i<j} ord (w_i - w_j) + 2 B(I)`, i.e. `ord Δ ≥ ½ ∑_{i<j} λ(z_i, z_j) + ⅙ B(I)`,
where `B(I)` is taken at a level `A` beyond which it no longer changes. -/
theorem lemma_7_2_series {R : Type*} [CommRing R] {n : ℕ} (w : Fin n → PowerSeries R)
    (hw : Function.Injective w) (p : Fin n → MvPolynomial (Fin 2) (PowerSeries R))
    (hp : ∀ s, ∀ m ∈ (p s).support, m 1 ≤ 1)
    (hdet : (Matrix.of fun i j =>
      MvPolynomial.eval ![w i, PowerSeries.X * d⁄dX (w i)] (p j)).det ≠ 0) :
    ∃ A : ℕ, (∀ A' ≥ A, clusterSize PowerSeries.X w A' = clusterSize PowerSeries.X w A) ∧
      6 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (w i - w j).order.toNat) +
          2 * clusterSize PowerSeries.X w A ≤
        12 * (Matrix.of fun i j =>
          MvPolynomial.eval ![w i, PowerSeries.X * d⁄dX (w i)] (p j)).det.order.toNat :=
  series_cluster_estimate w hw p hp hdet

/-! ## §8 -/

/-- Paper §8, proof of Proposition 8.1 ("This removes at most `4Cql²/η` indices"): the number of
indices with more than `t` incompatible neighbours, times `t + 1`, is at most the number of
ordered incompatible pairs (for a real threshold take `t` its floor). -/
theorem sec8_discard_count {N : ℕ} (inc : Finset (Fin N × Fin N)) (t : ℕ) :
    (Finset.univ.filter fun i => t < (inc.filter fun e => e.1 = i).card).card * (t + 1) ≤
      inc.card :=
  sec8_discard_count_proved inc t

/-- Paper §8, end of the proof of Proposition 8.1: if no `l` mutually compatible rows among the
remaining indices are linearly independent in a space of dimension `l`, and each remaining index
has at most `m` incompatible neighbours, then a single nonzero linear functional vanishes on all
but at most `(l - 1) m` of the remaining rows. -/
theorem sec8_selection {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {N l m : ℕ} (v : Fin N → V) (hdim : Module.finrank E V = l)
    (compat : Fin N → Fin N → Prop) (hsymm : ∀ i j, compat i j → compat j i) (Rset : Finset (Fin N))
    (hinc : ∀ i ∈ Rset, (Finset.univ.filter fun j => ¬ compat i j).card ≤ m)
    (hno : ∀ S ⊆ Rset, S.card = l → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → compat i j) →
      ¬ LinearIndependent E (fun i : S => v i)) :
    ∃ φ : Module.Dual E V, φ ≠ 0 ∧
      Rset.card - (l - 1) * m ≤ (Rset.filter fun i => φ (v i) = 0).card :=
  sec8_selection_proved v hdim compat hsymm Rset hinc hno

/-- Paper §8, (17), local form at a bad place: if each of `n` points has depth `W_i ≤ A` toward
one of `b` centers (its label), and two points toward the same center agree modulo `π` to the
power of the smaller integer part of their depths, then `∑_i W_i ≤ B(I) + A b + n` (at most `b`
singleton indices lost at each level, less than one unit of rounding per index). -/
theorem sec8_eq17_local {R : Type*} [CommRing R] {n b : ℕ} (π : R) (w : Fin n → R) (A : ℕ)
    (W : Fin n → ℝ) (label : Fin n → Fin b) (hA : ∀ i, W i ≤ A)
    (hc : ∀ i j, label i = label j → π ^ min ⌊W i⌋₊ ⌊W j⌋₊ ∣ w i - w j) :
    ∑ i, W i ≤ (clusterSize π w A : ℝ) + A * (b : ℝ) + n :=
  cluster_depth_count π w A W label hA hc

/-! ## §9 -/

/-- Paper §9, first paragraph: since the `z_i` are distinct and `M` is less than their number,
`Q` is nonzero; omitting the roots of `Q` (of degree at most `M - 2`) loses at most `M - 2`
indices. -/
theorem sec9_Q_ne_zero {E ι : Type*} [Field E] (P Q : Polynomial E) {M : ℕ}
    (hP : P.natDegree ≤ M) (hPQ : P ≠ 0 ∨ Q ≠ 0) (z dz : ι → E) (S : Finset ι)
    (hz : Set.InjOn z S) (hS : M < S.card)
    (hvan : ∀ i ∈ S, P.eval (z i) + Q.eval (z i) * dz i = 0) :
    Q ≠ 0 ∧ (Q.natDegree ≤ M - 2 →
      S.card - (M - 2) ≤ (S.filter fun i => Q.eval (z i) ≠ 0).card) :=
  sec9_Q_ne_zero_proved P Q hP hPQ z dz S hz hS hvan

/-- Paper §9, second paragraph: among at least `η N / 4` increasing indices below `N`, with
`J ≥ 16 / η` and `η N ≥ 16`, some gap `1 ≤ j ≤ J` between consecutive indices occurs at least
`η N / (8 J)` times. -/
theorem sec9_gap_pigeonhole {m N J : ℕ} (s : Fin m → ℕ) (hs : StrictMono s)
    (hN : ∀ t, s t < N) (η : ℝ) (hη : 0 < η) (hm : η * N / 4 ≤ m) (hJ : 16 / η ≤ J)
    (hηN : 16 ≤ η * N) :
    ∃ j ∈ Finset.Icc 1 J, η * N / (8 * J) ≤
      ((Finset.univ.filter fun t : Fin m =>
        ∃ h : t.val + 1 < m, s ⟨t.val + 1, h⟩ - s t = j).card : ℝ) :=
  sec9_gap_pigeonhole_proved s hs hN η hη hm hJ hηN

/-- Paper Lemma 9.1, proof: the vector field `U(z) = a + b z + c z²` is induced by the linear
system with matrix rows `(b/2, a)` and `(-c, -b/2)`: if `(u, v)' = M (u, v)` then
`(u / v)' = a + b (u / v) + c (u / v)²`. -/
theorem sec9_riccati {u v : ℂ → ℂ} {a b c t : ℂ}
    (hu : HasDerivAt u (b / 2 * u t + a * v t) t)
    (hv : HasDerivAt v (-c * u t - b / 2 * v t) t) (hvt : v t ≠ 0) :
    HasDerivAt (fun s => u s / v s) (a + b * (u t / v t) + c * (u t / v t) ^ 2) t :=
  sec9_riccati_proved hu hv hvt

/-! ## §10 -/

/-- Paper §10: for an integer `a` with `|a| ≥ 2` and `n > m ≥ 0`, the coefficient
`2 (a^n ∓ a^m)` is nonzero. -/
theorem sec10_coeff_ne_zero (a : ℤ) (ha : 2 ≤ |a|) {m n : ℕ} (hmn : m < n) :
    2 * (a ^ n - a ^ m) ≠ 0 ∧ 2 * (a ^ n + a ^ m) ≠ 0 :=
  sec10_coeff_ne_zero_proved a ha hmn

/-- Paper §10: `½ r² ∏_{p ∣ r} (1 - p^{-2}) ≫ r²`, with the explicit constant `1/4`. -/
theorem sec10_index_lower (r : ℕ) :
    (r : ℝ) ^ 2 / 4 ≤ 1 / 2 * (r : ℝ) ^ 2 * ∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) :=
  sec10_index_lower_proved r

/-- Paper §10: the group generated by a point `P` of finite order `r` and a point `Q` with
`[2] Q = 0` is finite, of order at most `2 r`. -/
theorem sec10_card_closure_le {G : Type*} [AddCommGroup G] (P Q : G) (hP : 0 < addOrderOf P)
    (hQ : 2 • Q = 0) :
    ((AddSubgroup.closure ({P, Q} : Set G) : AddSubgroup G) : Set G).Finite ∧
      ((AddSubgroup.closure ({P, Q} : Set G) : AddSubgroup G) : Set G).ncard ≤
        2 * addOrderOf P :=
  sec10_card_closure_le_proved P Q hP hQ

/-! ## §11 -/

/-- Paper §11: if the orbit of `x` is finite of size at most `T`, then `f^i(x) = f^j(x)` for some
`0 ≤ i < j ≤ T`. -/
theorem sec11_exists_iterate_eq {X : Type*} (f : X → X) (x : X) (T : ℕ)
    (hfin : (orbit f x).Finite) (hT : (orbit f x).ncard ≤ T) :
    ∃ i j, i < j ∧ j ≤ T ∧ f^[i] x = f^[j] x :=
  sec11_exists_iterate_eq_proved f x T hfin hT

/-- Paper §11: `∑_{0 ≤ i < j ≤ T} (d^i + d^j) ≤ 2 T² d^T`. -/
theorem sec11_sum_le (d T : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ Finset.range (T + 1), ∑ i ∈ Finset.range j, (d ^ i + d ^ j) ≤ 2 * T ^ 2 * d ^ T :=
  sec11_sum_le_proved d T hd

/-- Paper §11: for a rational map `f` of degree `d ≥ 2` over an algebraically closed field and
`i < j`, the equation `f^i(x) = f^j(x)` has at most `d^i + d^j` solutions in `ℙ¹`. -/
theorem sec11_card_solutions_le {k : Type*} [Field k] [IsAlgClosed k] (f : RatMapP1 k)
    (hd : 2 ≤ f.deg) {i j : ℕ} (hij : i < j) :
    {x | f.toFun^[i] x = f.toFun^[j] x}.Finite ∧
      {x | f.toFun^[i] x = f.toFun^[j] x}.ncard ≤ f.deg ^ i + f.deg ^ j :=
  sec11_card_solutions_le_proved f hd hij

/-- Paper Theorem A, second inequality, from the first (§11): for a rational map of degree
`d ≥ 2` over an algebraically closed field, every set of points whose orbits are finite of size
at most `T` is finite, of size at most `2 T² d^T`. -/
theorem theoremA_count_of_orbit_bound {k : Type*} [Field k] [IsAlgClosed k] (f : RatMapP1 k)
    (hd : 2 ≤ f.deg) (T : ℕ) (P : Set (ℙ k (Fin 2 → k)))
    (hP : ∀ x ∈ P, (orbit f.toFun x).Finite ∧ (orbit f.toFun x).ncard ≤ T) :
    P.Finite ∧ P.ncard ≤ 2 * T ^ 2 * f.deg ^ T :=
  theoremA_count_of_orbit_bound_proved f hd T P hP

/-- Paper §11, first sentence (orbit bound of Theorem A outside the flexible locus), as an
abstract implication: for a point whose orbit is already finite (premise `hfin`; a preperiodic
point), whose iterates all have canonical height zero (premise `hzero`, [CS]), and to which the
assertion of §3 applies (premise `hsec3`: the first `N` iterates cannot all be distinct with
canonical height at most `h_mod / N`), the orbit has size less than `N`. -/
theorem sec11_orbit_lt_of_sec3 {X : Type*} (f : X → X) (hhat : X → ℝ) (hmod : ℝ)
    (hmod0 : 0 < hmod) (N : ℕ) (x : X) (hzero : ∀ i, hhat (f^[i] x) = 0)
    (hsec3 : (∀ i j, i < j → j < N → f^[i] x ≠ f^[j] x) →
      ¬ ∀ i < N, hhat (f^[i] x) ≤ hmod / N)
    (hfin : (orbit f x).Finite) : (orbit f x).ncard < N :=
  sec11_orbit_lt_of_sec3_proved f hhat hmod hmod0 N x hzero hsec3 hfin

/-- Paper §11, Theorem B from the assertion of §3, as an abstract implication: if
`ĥ(f y) = d ĥ(y)` (premise `hequiv`, [CS]) and not all of the first `N` iterates of `x` have
canonical height at most `h_mod / N` (premise `hsec3`: the consequence of the §3 assertion once the
distinctness of the first `N` iterates of a wandering point is supplied), then
`ĥ(x) > h_mod / (N d^{N-1})`; hence `ĥ(x) ≥ d^{-e} h_mod` whenever `e ≥ N - 1 + log_d N`. -/
theorem sec11_theoremB_of_sec3 {X : Type*} (f : X → X) (hhat : X → ℝ) (d : ℕ) (hd : 2 ≤ d)
    (hequiv : ∀ y, hhat (f y) = d * hhat y) (hmod : ℝ) (hmod0 : 0 < hmod) (N : ℕ) (hN : 1 ≤ N)
    (x : X) (hsec3 : ¬ ∀ i < N, hhat (f^[i] x) ≤ hmod / N) (e : ℝ)
    (he : (N : ℝ) - 1 + Real.logb d N ≤ e) :
    hmod / (N * (d : ℝ) ^ (N - 1)) < hhat x ∧ (d : ℝ) ^ (-e) * hmod ≤ hhat x :=
  sec11_theoremB_of_sec3_proved f hhat d hd hequiv hmod hmod0 N hN x hsec3 e he

end MortonSilverman
