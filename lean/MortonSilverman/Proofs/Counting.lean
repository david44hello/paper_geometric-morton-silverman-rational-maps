-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilverman.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Counting steps of §§9–10

* `sec9_gap_pigeonhole_proved`: among the `m - 1` consecutive gaps of a strictly increasing
  sequence in `[0, N)`, few exceed `J`; pigeonhole over `[1, J]` gives a popular gap.
* `sec10_card_closure_le_proved`: `⟨P, Q⟩ = {a • P + b • Q : 0 ≤ a < ord P, 0 ≤ b < 2}`.
* `sec10_index_lower_proved`: `∏_{p ∣ r} (1 - p⁻²) ≥ ∏_{n=2}^{r} (1 - n⁻²) = (r + 1) / (2 r)`.
-/

namespace MortonSilverman

open scoped Classical
open Finset

/-! ### §9: the gap pigeonhole -/

/-- The gap pigeonhole for `k` gaps `G 0, …, G (k-1)`, each `≥ 1`, of total `< N`. -/
private theorem gap_pigeonhole_nat {k N J : ℕ} (G : ℕ → ℕ) (hG1 : ∀ i < k, 1 ≤ G i)
    (hsum : ∑ i ∈ range k, G i < N) (η : ℝ) (hη : 0 < η) (hk : η * N / 4 ≤ k + 1)
    (hJ : 16 / η ≤ J) (hηN : 16 ≤ η * N) :
    ∃ j ∈ Icc 1 J, η * N / (8 * J) ≤ (((range k).filter fun i => G i = j).card : ℝ) := by
  set C := (range k).filter fun i => G i ≤ J with hC
  set B := (range k).filter fun i => ¬ G i ≤ J with hB
  have hCB : C.card + B.card = k := by
    rw [hC, hB, card_filter_add_card_filter_not, card_range]
  have hBsum : B.card * (J + 1) ≤ ∑ i ∈ range k, G i := by
    calc B.card * (J + 1) = B.card • (J + 1) := (smul_eq_mul _ _).symm
      _ ≤ ∑ i ∈ B, G i := card_nsmul_le_sum B G (J + 1) (fun i hi => by
          rw [hB, mem_filter] at hi; omega)
      _ ≤ ∑ i ∈ range k, G i := sum_le_sum_of_subset (filter_subset _ _)
  have hBN : (B.card : ℝ) * (J + 1) < N := by exact_mod_cast hBsum.trans_lt hsum
  have hηJ : 16 ≤ η * J := by
    have := (div_le_iff₀ hη).mp hJ
    linarith
  have hJpos : (0 : ℝ) < J := by
    have : 0 < 16 / η := by positivity
    linarith
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hB16 : 16 * (B.card : ℝ) ≤ η * N := by
    have h1 : 16 * (B.card : ℝ) ≤ η * J * B.card := by nlinarith
    have h2 : (J : ℝ) * B.card ≤ N := by nlinarith
    nlinarith
  have hCcard : η * N / 8 ≤ (C.card : ℝ) := by
    have : (C.card : ℝ) + B.card = k := by exact_mod_cast hCB
    linarith
  have hJ1 : 1 ≤ J := by
    have : 0 < J := by exact_mod_cast hJpos
    omega
  have hmaps : ∀ i ∈ C, G i ∈ Icc 1 J := by
    intro i hi
    rw [hC, mem_filter, mem_range] at hi
    exact mem_Icc.mpr ⟨hG1 i hi.1, hi.2⟩
  have hne : (Icc 1 J).Nonempty := ⟨1, mem_Icc.mpr ⟨le_refl 1, hJ1⟩⟩
  have hb : (Icc 1 J).card • (η * N / (8 * J)) ≤ (C.card : ℝ) := by
    rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    calc (J : ℝ) * (η * N / (8 * J)) = η * N / 8 := by field_simp
      _ ≤ C.card := hCcard
  obtain ⟨j, hj, hcard⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  refine ⟨j, hj, hcard.trans ?_⟩
  exact_mod_cast card_le_card (fun i hi => by
    simp only [mem_filter, hC] at hi ⊢
    exact ⟨hi.1.1, hi.2⟩)

/-- Paper §9: pigeonhole on the gaps of a strictly increasing sequence. -/
public theorem sec9_gap_pigeonhole_proved {m N J : ℕ} (s : Fin m → ℕ) (hs : StrictMono s)
    (hN : ∀ t, s t < N) (η : ℝ) (hη : 0 < η) (hm : η * N / 4 ≤ m) (hJ : 16 / η ≤ J)
    (hηN : 16 ≤ η * N) :
    ∃ j ∈ Finset.Icc 1 J, η * N / (8 * J) ≤
      ((Finset.univ.filter fun t : Fin m =>
        ∃ h : t.val + 1 < m, s ⟨t.val + 1, h⟩ - s t = j).card : ℝ) := by
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  set f : ℕ → ℕ := fun n => s ⟨min n (m - 1), by omega⟩ with hf
  have hfval : ∀ n (h : n < m), f n = s ⟨n, h⟩ := by
    intro n h
    simp only [hf]
    congr 1
    exact Fin.ext (by dsimp only; omega)
  have hfmono : Monotone f := by
    intro a b hab
    simp only [hf]
    exact hs.monotone (Fin.mk_le_mk.mpr (by omega))
  have hG1 : ∀ i < m - 1, 1 ≤ f (i + 1) - f i := by
    intro i hi
    rw [hfval (i + 1) (by omega), hfval i (by omega)]
    have := hs (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i) :
      (⟨i, by omega⟩ : Fin m) < ⟨i + 1, by omega⟩)
    omega
  have hsum : ∑ i ∈ range (m - 1), (f (i + 1) - f i) < N := by
    rw [sum_range_tsub hfmono]
    have h2 : f (m - 1) < N := by
      rw [hfval (m - 1) (by omega)]
      exact hN _
    omega
  have hk : η * N / 4 ≤ ((m - 1 : ℕ) : ℝ) + 1 := by
    have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by norm_cast; omega
    rw [this]
    exact hm
  obtain ⟨j, hj, hcard⟩ := gap_pigeonhole_nat (fun i => f (i + 1) - f i) hG1 hsum η hη hk hJ hηN
  refine ⟨j, hj, hcard.trans ?_⟩
  have hsub : ((range (m - 1)).filter fun i => f (i + 1) - f i = j) ⊆
      (univ.filter fun t : Fin m =>
        ∃ h : t.val + 1 < m, s ⟨t.val + 1, h⟩ - s t = j).map Fin.valEmbedding := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    rw [mem_map]
    refine ⟨⟨i, by omega⟩, ?_, rfl⟩
    rw [mem_filter]
    refine ⟨mem_univ _, show i + 1 < m by omega, ?_⟩
    have e1 : s ⟨i + 1, by omega⟩ = f (i + 1) := (hfval _ _).symm
    have e2 : s ⟨i, by omega⟩ = f i := (hfval _ _).symm
    show s ⟨i + 1, _⟩ - s ⟨i, _⟩ = j
    rw [e1, e2]
    exact hi.2
  exact_mod_cast (card_le_card hsub).trans (card_map _).le

/-! ### §10: the group generated by `P` and a `2`-torsion point `Q` -/

private theorem zsmul_emod_two {G : Type*} [AddCommGroup G] (Q : G) (hQ : 2 • Q = 0) (b : ℤ) :
    (b % 2) • Q = b • Q := by
  have hQ2 : (2 : ℤ) • Q = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, natCast_zsmul]
    exact hQ
  conv_rhs => rw [← Int.emod_add_mul_ediv b 2]
  rw [add_zsmul, mul_comm, ← smul_smul, hQ2, smul_zero, add_zero]

private theorem closure_pair_subset_image {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : 0 < addOrderOf P) (hQ : 2 • Q = 0) :
    ((AddSubgroup.closure ({P, Q} : Set G) : AddSubgroup G) : Set G) ⊆
      (((Ico (0 : ℤ) (addOrderOf P) ×ˢ Ico (0 : ℤ) 2).image
        fun ab : ℤ × ℤ => ab.1 • P + ab.2 • Q : Finset G) : Set G) := by
  intro x hx
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hx
  obtain ⟨a, b, rfl⟩ := hx
  have hn : (0 : ℤ) < addOrderOf P := by exact_mod_cast hP
  rw [Finset.mem_coe, mem_image]
  refine ⟨(a % addOrderOf P, b % 2), ?_, ?_⟩
  · rw [mem_product, mem_Ico, mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, by omega, by omega⟩
  · show (a % (addOrderOf P : ℤ)) • P + (b % 2) • Q = a • P + b • Q
    rw [mod_addOrderOf_zsmul, zsmul_emod_two Q hQ]

/-- Paper §10: `⟨P, Q⟩` with `ord P = r` and `[2] Q = 0` has at most `2 r` elements. -/
public theorem sec10_card_closure_le_proved {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : 0 < addOrderOf P) (hQ : 2 • Q = 0) :
    ((AddSubgroup.closure ({P, Q} : Set G) : AddSubgroup G) : Set G).Finite ∧
      ((AddSubgroup.closure ({P, Q} : Set G) : AddSubgroup G) : Set G).ncard ≤
        2 * addOrderOf P := by
  have hsub := closure_pair_subset_image P Q hP hQ
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc _ ≤ _ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ (Ico (0 : ℤ) (addOrderOf P) ×ˢ Ico (0 : ℤ) 2).card := card_image_le
    _ = 2 * addOrderOf P := by
      rw [card_product, Int.card_Ico, Int.card_Ico]
      simp only [sub_zero, Int.toNat_natCast]
      rw [mul_comm]
      rfl

/-! ### §10: the index lower bound -/

/-- Telescoping: `∏_{n=2}^{r} (1 - n⁻²) = (r + 1) / (2 r)` for `r ≥ 1`. -/
private theorem prod_Icc_one_sub_inv_sq (r : ℕ) (hr : 1 ≤ r) :
    ∏ n ∈ Icc 2 r, (1 - ((n : ℝ) ^ 2)⁻¹) = (r + 1) / (2 * r) := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [Icc_eq_empty (by norm_num)]
    norm_num
  | succ r hr ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have h0 : (0 : ℝ) < r := by exact_mod_cast hr
    have h0' : (r : ℝ) ≠ 0 := h0.ne'
    have h1 : (r : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private theorem one_sub_inv_sq_mem {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 1 - ((n : ℝ) ^ 2)⁻¹ ∧ 1 - ((n : ℝ) ^ 2)⁻¹ ≤ 1 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hinv : ((n : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4
  have hinv0 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
  constructor <;> linarith

/-- `∏_{p ∣ r} (1 - p⁻²) ≥ 1/2` for `r ≥ 1`. -/
private theorem half_le_prod_primeFactors (r : ℕ) (hr : 0 < r) :
    (1 : ℝ) / 2 ≤ ∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) := by
  have hsub : r.primeFactors ⊆ Icc 2 r := fun p hp => by
    rw [Nat.mem_primeFactors] at hp
    exact mem_Icc.mpr ⟨hp.1.two_le, Nat.le_of_dvd hr hp.2.1⟩
  have h1 : ∏ n ∈ Icc 2 r \ r.primeFactors, (1 - ((n : ℝ) ^ 2)⁻¹) ≤ 1 :=
    prod_le_one₀ (fun n hn => (one_sub_inv_sq_mem (mem_Icc.mp (mem_sdiff.mp hn).1).1).1)
      (fun n hn => (one_sub_inv_sq_mem (mem_Icc.mp (mem_sdiff.mp hn).1).1).2)
  have h2 : 0 ≤ ∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) :=
    prod_nonneg (fun p hp => (one_sub_inv_sq_mem (mem_Icc.mp (hsub hp)).1).1)
  have hprod : ∏ n ∈ Icc 2 r, (1 - ((n : ℝ) ^ 2)⁻¹) ≤
      ∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) := by
    rw [← prod_sdiff hsub]
    calc _ ≤ 1 * ∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = _ := one_mul _
  refine le_trans ?_ hprod
  rw [prod_Icc_one_sub_inv_sq r hr]
  have : (0 : ℝ) < r := by exact_mod_cast hr
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- Paper §10: `½ r² ∏_{p ∣ r} (1 - p⁻²) ≥ r² / 4`. -/
public theorem sec10_index_lower_proved (r : ℕ) :
    (r : ℝ) ^ 2 / 4 ≤ 1 / 2 * (r : ℝ) ^ 2 * ∏ p ∈ r.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hhalf := half_le_prod_primeFactors r hr
  have hr2 : 0 ≤ (r : ℝ) ^ 2 := by positivity
  nlinarith

end MortonSilverman
