-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilverman.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Elementary steps of §§4, 6, 7, 9, 10, 11

Counting and arithmetic facts used in the paper's proof, and the §11 deductions of the orbit
bound of Theorem A and of Theorem B from the assertion of §3, stated as abstract implications.
-/

namespace MortonSilverman

open scoped Classical

/-! ## §4 -/

public theorem sec4_eq6_proved {ι : Type*} (s : Finset ι) (R : ι → ℕ) :
    (s.filter fun v => 0 < R v).card ≤ ∑ v ∈ s, R v := by
  calc (s.filter fun v => 0 < R v).card = ∑ v ∈ s.filter (fun v => 0 < R v), 1 := by simp
    _ ≤ ∑ v ∈ s.filter (fun v => 0 < R v), R v :=
        Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ s, R v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)

public theorem sec4_eq8_tail_proved (d R : ℝ) (hd : 1 < d) (hR : 0 ≤ R) (N j₀ : ℕ) (hN : 1 ≤ N)
    (hj₀ : (N : ℝ) ≤ d ^ j₀) (J : ℕ) :
    ∑ j ∈ Finset.Ico j₀ J, (d ^ (j + 1))⁻¹ * R ≤ R / ((d - 1) * N) := by
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set g : ℕ → ℝ := fun j => (d ^ j)⁻¹ / (d - 1) with hg
  have hterm : ∀ j, (d ^ (j + 1))⁻¹ = g j - g (j + 1) := by
    intro j
    simp only [hg, pow_succ]
    field_simp
  have hsum : ∑ j ∈ Finset.Ico j₀ J, (d ^ (j + 1))⁻¹ ≤ g j₀ := by
    rw [Finset.sum_Ico_eq_sum_range]
    have htel := Finset.sum_range_sub' (fun k => g (j₀ + k)) (J - j₀)
    have hnn : 0 ≤ g (j₀ + (J - j₀)) :=
      div_nonneg (inv_nonneg.mpr (pow_nonneg hd0.le _)) hd1.le
    calc ∑ k ∈ Finset.range (J - j₀), (d ^ (j₀ + k + 1))⁻¹
        = ∑ k ∈ Finset.range (J - j₀), (g (j₀ + k) - g (j₀ + (k + 1))) :=
          Finset.sum_congr rfl fun k _ => by rw [hterm]; rfl
      _ = g (j₀ + 0) - g (j₀ + (J - j₀)) := htel
      _ ≤ g j₀ := by simp only [add_zero]; linarith
  have hinv : (d ^ j₀)⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hN0 hj₀
  have hg0 : g j₀ ≤ 1 / ((d - 1) * N) := by
    simp only [hg]
    rw [div_eq_mul_inv, one_div, mul_inv, mul_comm ((d - 1)⁻¹)]
    exact mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hd1.le)
  calc ∑ j ∈ Finset.Ico j₀ J, (d ^ (j + 1))⁻¹ * R
      = (∑ j ∈ Finset.Ico j₀ J, (d ^ (j + 1))⁻¹) * R := by rw [Finset.sum_mul]
    _ ≤ g j₀ * R := mul_le_mul_of_nonneg_right hsum hR
    _ ≤ (1 / ((d - 1) * N)) * R := mul_le_mul_of_nonneg_right hg0 hR
    _ = R / ((d - 1) * N) := by ring

/-! ## §6 -/

public theorem sec6_eq12_proved {N : ℕ} (W : Fin N → ℝ) (d k H c : ℝ) (hd : 1 ≤ d)
    (hkH : 0 < k * H) (hc0 : 0 < c) (hc1 : c ≤ 1) (hW0 : ∀ i, 0 ≤ W i)
    (hW1 : ∀ i, W i ≤ 4 * d * k * H)
    (havg : c / 2 * k * H ≤ (1 / (N : ℝ)) * ∑ i, W i) :
    c / (16 * d) * N ≤ ((Finset.univ.filter fun i => c / (16 * d) * k * H ≤ W i).card : ℝ) := by
  set η := c / (16 * d) with hη
  set S := Finset.univ.filter fun i => η * k * H ≤ W i with hS
  have hd0 : 0 < d := by linarith
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      simp at havg
      nlinarith
    · exact_mod_cast h
  have hη0 : 0 ≤ η := div_nonneg hc0.le (by linarith)
  have h1 : ∑ i ∈ S, W i ≤ S.card * (4 * d * k * H) := by
    have := Finset.sum_le_card_nsmul S W (4 * d * k * H) (fun i _ => hW1 i)
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ η * k * H ≤ W i), W i ≤ N * (η * k * H) := by
    calc ∑ i ∈ Finset.univ.filter (fun i => ¬ η * k * H ≤ W i), W i
        ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ η * k * H ≤ W i), η * k * H :=
          Finset.sum_le_sum fun i hi => le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2)
      _ = (Finset.univ.filter (fun i => ¬ η * k * H ≤ W i)).card * (η * k * H) := by simp
      _ ≤ N * (η * k * H) := by
          apply mul_le_mul_of_nonneg_right _ (by rw [mul_assoc]; exact mul_nonneg hη0 hkH.le)
          have := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun i => ¬ η * k * H ≤ W i)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
  have hsplit : ∑ i, W i ≤ S.card * (4 * d * k * H) + N * (η * k * H) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => η * k * H ≤ W i)]
    linarith
  have havg' : c / 2 * k * H * N ≤ ∑ i, W i := by
    have := mul_le_mul_of_nonneg_right havg hN.le
    calc c / 2 * k * H * N ≤ 1 / (N : ℝ) * (∑ i, W i) * N := this
      _ = ∑ i, W i := by field_simp
  have key : c / 2 * N ≤ S.card * (4 * d) + N * η := by
    have h := havg'.trans hsplit
    have h' : (k * H) * (c / 2 * N) ≤ (k * H) * (S.card * (4 * d) + N * η) := by
      calc (k * H) * (c / 2 * N) = c / 2 * k * H * N := by ring
        _ ≤ S.card * (4 * d * k * H) + N * (η * k * H) := h
        _ = (k * H) * (S.card * (4 * d) + N * η) := by ring
    exact le_of_mul_le_mul_left h' hkH
  have hηle : N * η ≤ N * (c / 16) := by
    apply mul_le_mul_of_nonneg_left _ hN.le
    rw [hη]
    exact div_le_div_of_nonneg_left hc0.le (by norm_num) (by linarith)
  have h4 : η * N * (4 * d) = c * N / 4 := by
    rw [hη]
    field_simp
    ring
  have hcN : 0 ≤ c * N := mul_nonneg hc0.le hN.le
  have hfin : η * N * (4 * d) ≤ S.card * (4 * d) := by
    rw [h4]
    nlinarith [key, hηle, hcN]
  exact le_of_mul_le_mul_right hfin (by linarith)

/-! ## §7 -/

private theorem sq_div_four_even (q : ℕ) : (2 * q) ^ 2 / 4 = q ^ 2 := by
  have h : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
  rw [h, Nat.mul_div_cancel_left _ (by norm_num)]

private theorem sq_div_four_odd (q : ℕ) : (2 * q + 1) ^ 2 / 4 = q ^ 2 + q := by
  have h : (2 * q + 1) ^ 2 = 1 + 4 * (q ^ 2 + q) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]
  norm_num

private theorem sq_div_four_succ (n : ℕ) : (n + 1) ^ 2 / 4 = n ^ 2 / 4 + (n + 1) / 2 := by
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · rw [sq_div_four_even, sq_div_four_odd]
    have : (2 * q + 1) / 2 = q := by omega
    rw [this]
  · have e : 2 * q + 1 + 1 = 2 * (q + 1) := by ring
    rw [e, sq_div_four_even, sq_div_four_odd]
    have : 2 * (q + 1) / 2 = q + 1 := by omega
    rw [this]
    ring

public theorem sec7_least_weights_sum_proved (n : ℕ) :
    ∑ m ∈ Finset.range n, (m + 1) / 2 = n ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, sq_div_four_succ]

/-- The monomials of weight at most `w` (`W^i Y^j`, `j ≤ 1`, `i + j ≤ w`) number at most `2w + 1`. -/
private theorem card_low_weight_le (w : ℕ) (T : Finset (ℕ × ℕ))
    (hT : ∀ m ∈ T, m.2 ≤ 1 ∧ m.1 + m.2 ≤ w) : T.card ≤ 2 * w + 1 := by
  have hsub : T ⊆ (Finset.range (w + 1) ×ˢ {0}) ∪ (Finset.range w ×ˢ {1}) := by
    intro m hm
    obtain ⟨h1, h2⟩ := hT m hm
    rcases m with ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
    simp only at h1 h2
    omega
  calc T.card ≤ ((Finset.range (w + 1) ×ˢ {0}) ∪ (Finset.range w ×ˢ {1})).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (w + 1) ×ˢ ({0} : Finset ℕ)).card + (Finset.range w ×ˢ ({1} : Finset ℕ)).card :=
        Finset.card_union_le _ _
    _ = 2 * w + 1 := by simp; ring

public theorem sec7_least_weights_le_proved (S : Finset (ℕ × ℕ)) (hS : ∀ m ∈ S, m.2 ≤ 1) :
    S.card ^ 2 / 4 ≤ ∑ m ∈ S, (m.1 + m.2) := by
  induction S using Finset.induction_on_max_value (fun m : ℕ × ℕ => m.1 + m.2) with
  | empty => simp
  | insert a s has hmax ih =>
    have ih' := ih fun m hm => hS m (Finset.mem_insert_of_mem hm)
    have hcard : (insert a s).card ≤ 2 * (a.1 + a.2) + 1 :=
      card_low_weight_le _ _ fun m hm => by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact ⟨hS _ (Finset.mem_insert_self _ _), le_rfl⟩
        · exact ⟨hS m hm, hmax m hm'⟩
    rw [Finset.card_insert_of_notMem has] at hcard ⊢
    rw [Finset.sum_insert has, sq_div_four_succ]
    have : (s.card + 1) / 2 ≤ a.1 + a.2 := by omega
    omega

private theorem cast_sq_div_four_even (q : ℕ) : (((2 * q) ^ 2 / 4 : ℕ) : ℚ) = (q : ℚ) ^ 2 := by
  rw [sq_div_four_even]; push_cast; ring

private theorem cast_sq_div_four_odd (q : ℕ) :
    (((2 * q + 1) ^ 2 / 4 : ℕ) : ℚ) = (q : ℚ) ^ 2 + q := by
  rw [sq_div_four_odd]; push_cast; ring

public theorem sec7_excess_proved (n : ℕ) :
    (Even n → ((n ^ 2 / 4 : ℕ) : ℚ) - (n : ℚ) * ((n : ℚ) - 1) / 4 = (n : ℚ) / 4) ∧
    (Odd n → ((n ^ 2 / 4 : ℕ) : ℚ) - (n : ℚ) * ((n : ℚ) - 1) / 4 = ((n : ℚ) - 1) / 4) ∧
    (2 ≤ n → (n : ℚ) / 6 ≤ ((n ^ 2 / 4 : ℕ) : ℚ) - (n : ℚ) * ((n : ℚ) - 1) / 4) := by
  have heven : ∀ q : ℕ, (((2 * q) ^ 2 / 4 : ℕ) : ℚ) - ((2 * q : ℕ) : ℚ) * (((2 * q : ℕ) : ℚ) - 1) / 4
      = ((2 * q : ℕ) : ℚ) / 4 := by
    intro q; rw [cast_sq_div_four_even]; push_cast; ring
  have hodd : ∀ q : ℕ, (((2 * q + 1) ^ 2 / 4 : ℕ) : ℚ) -
      ((2 * q + 1 : ℕ) : ℚ) * (((2 * q + 1 : ℕ) : ℚ) - 1) / 4 = (((2 * q + 1 : ℕ) : ℚ) - 1) / 4 := by
    intro q; rw [cast_sq_div_four_odd]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q, rfl⟩
    rw [← two_mul]; exact heven q
  · rintro ⟨q, rfl⟩
    exact hodd q
  · intro hn
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · rw [heven q]; push_cast
      have : (0 : ℚ) ≤ q := by positivity
      linarith
    · rw [hodd q]; push_cast
      have : (1 : ℚ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      linarith

/-! ## §9 -/

public theorem sec9_Q_ne_zero_proved {E ι : Type*} [Field E] (P Q : Polynomial E) {M : ℕ}
    (hP : P.natDegree ≤ M) (hPQ : P ≠ 0 ∨ Q ≠ 0) (z dz : ι → E) (S : Finset ι)
    (hz : Set.InjOn z S) (hS : M < S.card)
    (hvan : ∀ i ∈ S, P.eval (z i) + Q.eval (z i) * dz i = 0) :
    Q ≠ 0 ∧ (Q.natDegree ≤ M - 2 →
      S.card - (M - 2) ≤ (S.filter fun i => Q.eval (z i) ≠ 0).card) := by
  have hQ : Q ≠ 0 := by
    rintro rfl
    have hP0 : P ≠ 0 := hPQ.resolve_right (by simp)
    apply hP0
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (S.image z)
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      simpa using hvan i hi
    · rw [Finset.card_image_of_injOn hz]; omega
  refine ⟨hQ, fun hdeg => ?_⟩
  have hroots : (S.filter fun i => Q.eval (z i) = 0).card ≤ M - 2 := by
    have hinj : Set.InjOn z (S.filter fun i => Q.eval (z i) = 0) :=
      hz.mono (by intro i hi; exact (Finset.mem_filter.mp hi).1)
    rw [← Finset.card_image_of_injOn hinj]
    calc ((S.filter fun i => Q.eval (z i) = 0).image z).card ≤ Q.roots.toFinset.card := by
          apply Finset.card_le_card
          intro y hy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
          exact (Finset.mem_filter.mp hi).2
      _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ M - 2 := hdeg
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i => Q.eval (z i) = 0)
  simp only [ne_eq] at hsplit ⊢
  omega

public theorem sec9_riccati_proved {u v : ℂ → ℂ} {a b c t : ℂ}
    (hu : HasDerivAt u (b / 2 * u t + a * v t) t)
    (hv : HasDerivAt v (-c * u t - b / 2 * v t) t) (hvt : v t ≠ 0) :
    HasDerivAt (fun s => u s / v s) (a + b * (u t / v t) + c * (u t / v t) ^ 2) t := by
  convert hu.div hv hvt using 1
  field_simp
  ring

/-! ## §10 -/

public theorem sec10_coeff_ne_zero_proved (a : ℤ) (ha : 2 ≤ |a|) {m n : ℕ} (hmn : m < n) :
    2 * (a ^ n - a ^ m) ≠ 0 ∧ 2 * (a ^ n + a ^ m) ≠ 0 := by
  have hpos : 0 < |a| ^ m := pow_pos (by linarith) m
  have hlt : |a| ^ m < |a| ^ n := by
    calc |a| ^ m < 2 * |a| ^ m := by linarith
      _ ≤ |a| * |a| ^ m := by nlinarith
      _ = |a| ^ (m + 1) := by ring
      _ ≤ |a| ^ n := pow_le_pow_right₀ (by linarith) hmn
  have h1 : a ^ n ≠ a ^ m := by
    intro h
    have := congrArg abs h
    rw [abs_pow, abs_pow] at this
    linarith
  have h2 : a ^ n ≠ -a ^ m := by
    intro h
    have := congrArg abs h
    rw [abs_neg, abs_pow, abs_pow] at this
    linarith
  constructor
  · intro h; apply h1; linarith
  · intro h; apply h2; linarith

/-! ## §11 -/

private theorem iterate_eq_lt {X : Type*} (f : X → X) (x : X) {i j : ℕ} (hij : i < j)
    (h : f^[i] x = f^[j] x) : ∀ l, ∃ l' < j, f^[l] x = f^[l'] x := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    by_cases hl : l < j
    · exact ⟨l, hl, rfl⟩
    · push Not at hl
      obtain ⟨l', hl', he⟩ := ih (l - j + i) (by omega)
      refine ⟨l', hl', ?_⟩
      rw [← he]
      have e : l = (l - j) + j := by omega
      conv_lhs => rw [e]
      rw [Function.iterate_add_apply, ← h, ← Function.iterate_add_apply]

public theorem sec11_orbit_lt_of_sec3_proved {X : Type*} (f : X → X) (hhat : X → ℝ) (hmod : ℝ)
    (hmod0 : 0 < hmod) (N : ℕ) (x : X) (hzero : ∀ i, hhat (f^[i] x) = 0)
    (hsec3 : (∀ i j, i < j → j < N → f^[i] x ≠ f^[j] x) →
      ¬ ∀ i < N, hhat (f^[i] x) ≤ hmod / N)
    (hfin : (orbit f x).Finite) : (orbit f x).ncard < N := by
  by_contra hge
  push Not at hge
  have hdist : ∀ i j, i < j → j < N → f^[i] x ≠ f^[j] x := by
    intro i j hij hjN h
    have hsub : orbit f x ⊆ (((Finset.range j).image fun l => f^[l] x : Finset X) : Set X) := by
      rintro y ⟨l, rfl⟩
      obtain ⟨l', hl', he⟩ := iterate_eq_lt f x hij h l
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨l', hl', he.symm⟩
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : (orbit f x).ncard ≤ j :=
      h1.trans (Finset.card_image_le.trans (Finset.card_range j).le)
    omega
  apply hsec3 hdist
  intro i _
  rw [hzero i]
  exact div_nonneg hmod0.le (Nat.cast_nonneg N)

public theorem sec11_theoremB_of_sec3_proved {X : Type*} (f : X → X) (hhat : X → ℝ) (d : ℕ)
    (hd : 2 ≤ d) (hequiv : ∀ y, hhat (f y) = d * hhat y) (hmod : ℝ) (hmod0 : 0 < hmod) (N : ℕ)
    (hN : 1 ≤ N) (x : X) (hsec3 : ¬ ∀ i < N, hhat (f^[i] x) ≤ hmod / N) (e : ℝ)
    (he : (N : ℝ) - 1 + Real.logb d N ≤ e) :
    hmod / (N * (d : ℝ) ^ (N - 1)) < hhat x ∧ (d : ℝ) ^ (-e) * hmod ≤ hhat x := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hiter : ∀ i, hhat (f^[i] x) = (d : ℝ) ^ i * hhat x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', hequiv, ih]; ring
  push Not at hsec3
  obtain ⟨i, hi, hlt⟩ := hsec3
  rw [hiter] at hlt
  have hdi : (0 : ℝ) < (d : ℝ) ^ i := pow_pos hd0 i
  have hx : 0 < hhat x := by
    by_contra h
    push Not at h
    have h1 : (d : ℝ) ^ i * hhat x ≤ 0 := by nlinarith
    have h2 : 0 < hmod / N := div_pos hmod0 hN0
    linarith
  have hpow : (d : ℝ) ^ i ≤ (d : ℝ) ^ (N - 1) := pow_le_pow_right₀ hd1.le (by omega)
  have hDN : (0 : ℝ) < N * (d : ℝ) ^ (N - 1) := mul_pos hN0 (pow_pos hd0 _)
  have h1 : hmod / (N * (d : ℝ) ^ (N - 1)) < hhat x := by
    rw [div_lt_iff₀ hDN]
    have hlt' : hmod < (d : ℝ) ^ i * hhat x * N := by
      rw [div_lt_iff₀ hN0] at hlt
      exact hlt
    calc hmod < (d : ℝ) ^ i * hhat x * N := hlt'
      _ ≤ (d : ℝ) ^ (N - 1) * hhat x * N := by gcongr
      _ = hhat x * (N * (d : ℝ) ^ (N - 1)) := by ring
  refine ⟨h1, ?_⟩
  have hle : (d : ℝ) ^ (-e) ≤ 1 / (N * (d : ℝ) ^ (N - 1)) := by
    have hmono : (d : ℝ) ^ (-e) ≤ (d : ℝ) ^ (-((N : ℝ) - 1 + Real.logb d N)) :=
      Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith)
    have hcast : ((N : ℝ) - 1) = ((N - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hN]; simp
    calc (d : ℝ) ^ (-e) ≤ (d : ℝ) ^ (-((N : ℝ) - 1 + Real.logb d N)) := hmono
      _ = 1 / (N * (d : ℝ) ^ (N - 1)) := by
          rw [Real.rpow_neg hd0.le, Real.rpow_add hd0, Real.rpow_logb hd0 hd1.ne' hN0, hcast,
            Real.rpow_natCast]
          field_simp
  calc (d : ℝ) ^ (-e) * hmod ≤ 1 / (N * (d : ℝ) ^ (N - 1)) * hmod :=
        mul_le_mul_of_nonneg_right hle hmod0.le
    _ = hmod / (N * (d : ℝ) ^ (N - 1)) := by ring
    _ ≤ hhat x := h1.le

end MortonSilverman
