-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilverman.Proofs.ClusterDet.Series
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-! # Depth toward finitely many centers
At each level only one singleton can be charged to a given center. Combined
with the determinant estimate, this bounds the total depth at all bad
places after the pair contribution has been subtracted.
-/

namespace MortonSilverman

open Finset PowerSeries
open scoped Classical

variable {R : Type*} [CommRing R] {n b : ℕ}

private theorem singleton_loss (π : R) (w : Fin n → R) (a : ℕ)
    (s : Finset (Fin n)) (label : Fin n → Fin b)
    (h : ∀ i ∈ s, ∀ j ∈ s, label i = label j → π ^ a ∣ w i - w j) :
    s.card ≤ (∑ U ∈ levelClasses π w a with 2 ≤ U.card, U.card) + b := by
  let groups := (levelClasses π w a).filter (fun U => 2 ≤ U.card)
  let big := groups.biUnion id
  have single : (s \ big).card ≤ b := by
    rw [← Fintype.card_fin b, ← card_univ]
    refine card_le_card_of_injOn label (fun _ _ => mem_univ _) ?_
    intro i hi j hj heq
    by_contra hne
    obtain ⟨his, hi'⟩ := mem_sdiff.mp hi
    have hjs := (mem_sdiff.mp hj).1
    let U := univ.filter fun t => π ^ a ∣ w i - w t
    have hui : i ∈ U := by simp [U]
    have huj : j ∈ U := mem_filter.mpr ⟨mem_univ _, h i his j hjs heq⟩
    have hu : U ∈ groups := mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩,
      one_lt_card.mpr ⟨i, hui, j, huj, hne⟩⟩
    exact hi' (mem_biUnion.mpr ⟨U, hu, hui⟩)
  have hbig : big.card ≤ ∑ U ∈ groups, U.card := card_biUnion_le
  have hun : s.card ≤ (s \ big).card + big.card := by
    rw [card_sdiff_add_card]
    exact card_le_card subset_union_left
  exact hun.trans ((Nat.add_le_add single hbig).trans_eq (add_comm _ _))

/-- Count whole levels toward b centers, with at most b lost points per level. -/
public theorem cluster_level_count (π : R) (w : Fin n → R) (A : ℕ)
    (depth : Fin n → ℕ) (label : Fin n → Fin b) (hA : ∀ i, depth i ≤ A)
    (hc : ∀ i j, label i = label j → π ^ min (depth i) (depth j) ∣ w i - w j) :
    ∑ i, depth i ≤ clusterSize π w A + A * b := by
  have he (i : Fin n) : depth i = ∑ a ∈ Icc 1 A, (if a ≤ depth i then 1 else 0 : ℕ) := by
    rw [← Finset.card_filter]
    have ht : (Icc 1 A).filter (fun a => a ≤ depth i) = Icc 1 (depth i) := by
      ext a
      simp only [mem_filter, mem_Icc]
      have := hA i
      omega
    rw [ht, Nat.card_Icc]
    omega
  rw [sum_congr rfl (fun i _ => he i), sum_comm, clusterSize]
  have hb : A * b = ∑ _a ∈ Icc 1 A, b := by rw [sum_const, Nat.card_Icc, smul_eq_mul]; simp
  rw [hb, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← Finset.card_filter]
  refine singleton_loss π w a _ label fun i hi j hj hij => ?_
  exact (pow_dvd_pow π (le_min (mem_filter.mp hi).2 (mem_filter.mp hj).2)).trans (hc i j hij)

/-- The local form of the lower bound (17), allowing fractional depths.
There is at most one unit of rounding loss per point. -/
public theorem cluster_depth_count (π : R) (w : Fin n → R) (A : ℕ)
    (W : Fin n → ℝ) (label : Fin n → Fin b) (hA : ∀ i, W i ≤ A)
    (hc : ∀ i j, label i = label j → π ^ min ⌊W i⌋₊ ⌊W j⌋₊ ∣ w i - w j) :
    ∑ i, W i ≤ (clusterSize π w A : ℝ) + A * (b : ℝ) + n := by
  have h := cluster_level_count π w A (fun i => ⌊W i⌋₊) label
    (fun i => Nat.floor_le_of_le (hA i)) hc
  calc
    _ ≤ ∑ i, ((⌊W i⌋₊ : ℝ) + 1) := sum_le_sum fun i _ => (Nat.lt_floor_add_one _).le
    _ = ((∑ i, ⌊W i⌋₊ : ℕ) : ℝ) + n := by simp [sum_add_distrib]
    _ ≤ _ := by exact_mod_cast Nat.add_le_add_right h n

private theorem local_depth (w : Fin n → PowerSeries R) (hw : Function.Injective w)
    (p : Fin n → MvPolynomial (Fin 2) (PowerSeries R))
    (hp : ∀ j, ∀ m ∈ (p j).support, m 1 ≤ 1)
    (hdet : (Matrix.of fun i j =>
        MvPolynomial.eval ![w i, X * derivative (w i)] (p j)).det ≠ 0)
    (W : Fin n → ℝ) (label : Fin n → Fin b) (A : ℕ) (hA : ∀ i, W i ≤ A)
    (hc : ∀ i j, label i = label j → X ^ min ⌊W i⌋₊ ⌊W j⌋₊ ∣ w i - w j) :
    ∑ i, W i + 3 * ((∑ i, ∑ j : Fin n with i < j, (w i - w j).order.toNat : ℕ) : ℝ) ≤
      6 * ((Matrix.of fun i j =>
        MvPolynomial.eval ![w i, X * derivative (w i)] (p j)).det.order.toNat : ℝ) + A * (b : ℝ) + n := by
  obtain ⟨L, hst, hd⟩ := series_cluster_estimate w hw p hp hdet
  have hB : clusterSize X w A ≤ clusterSize X w L := by
    rw [← hst (max A L) (le_max_right _ _)]
    exact sum_le_sum_of_subset (Icc_subset_Icc_right (le_max_left _ _))
  have hmass := cluster_depth_count X w A W label hA hc
  have hnat : 3 * (∑ i, ∑ j : Fin n with i < j, (w i - w j).order.toNat) +
      clusterSize X w A ≤ 6 * (Matrix.of fun i j =>
        MvPolynomial.eval ![w i, X * derivative (w i)] (p j)).det.order.toNat := by omega
  have hr := Nat.cast_le (α := ℝ) |>.mpr hnat
  push_cast at hr ⊢
  linarith only [hmass, hr]

/-- Combine the determinant bound and the singleton count over the bad places.
Here H is the sum of the selected heights, C the logarithmic canonical
divisor degree, and G the good-place pair sum. The two global hypotheses
are the upper bound from (13) and the product formula for pairs. The
coefficient 3 on H is independent of the number 2M of selected rows. -/
public theorem total_depth_bound {V : Type*} [Fintype V] (M : ℕ)
    (w : V → Fin (2*M) → PowerSeries R) (hw : ∀ v, Function.Injective (w v))
    (p : V → Fin (2*M) → MvPolynomial (Fin 2) (PowerSeries R))
    (hp : ∀ v j, ∀ m ∈ (p v j).support, m 1 ≤ 1)
    (hdet : ∀ v, (Matrix.of fun i j =>
        MvPolynomial.eval ![w v i, X * derivative (w v i)] (p v j)).det ≠ 0)
    (W : V → Fin (2*M) → ℝ) (label : V → Fin (2*M) → Fin b)
    (A : V → ℕ) (hA : ∀ v i, W v i ≤ A v)
    (hc : ∀ v i j, label v i = label v j →
      X ^ min ⌊W v i⌋₊ ⌊W v j⌋₊ ∣ w v i - w v j)
    (H C G : ℝ)
    (hglobal : ∑ v, ((Matrix.of fun i j =>
        MvPolynomial.eval ![w v i, X * derivative (w v i)] (p v j)).det.order.toNat : ℝ)
      ≤ M * H + ((M : ℝ) - 1) * C)
    (hpairs : ∑ v, ((∑ i, ∑ j : Fin (2*M) with i < j, (w v i - w v j).order.toNat : ℕ) : ℝ)
      + G = (2 * (M : ℝ) - 1) * H) :
    ∑ i, ∑ v, W v i ≤
      3 * H + 6 * ((M : ℝ) - 1) * C + 3 * G +
        (b : ℝ) * ∑ v, (A v : ℝ) + 2 * (M : ℝ) * Fintype.card V := by
  have h := sum_le_sum (s := univ) fun v _ => local_depth (w v) (hw v) (p v) (hp v)
    (hdet v) (W v) (label v) (A v) (hA v) (hc v)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at h
  rw [sum_comm]
  push_cast at h hpairs
  linarith only [h, hglobal, hpairs]

end MortonSilverman
