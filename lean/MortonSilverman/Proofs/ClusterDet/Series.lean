-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilverman.Proofs.ClusterDet
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Order

/-! # The local estimate over formal power series
The logarithmic derivative in the parameter preserves all congruences.
The pair depths and the sum over nonsingleton clusters stabilize after
the largest order of a pairwise difference.
-/

namespace MortonSilverman

open Finset PowerSeries
open scoped Classical

variable {R : Type*} [CommRing R] {n : ℕ}

/-- In a local parameter X, multiplication by X restores the order which
differentiation may lose. This uses no assumption on the characteristic. -/
public theorem log_velocity_congr (a : ℕ) (u v : PowerSeries R)
    (h : X ^ a ∣ u - v) : X ^ a ∣ X * derivative u - X * derivative v := by
  rw [← mul_sub, ← map_sub, X_pow_dvd_iff]
  intro m hm
  cases m with
  | zero => exact coeff_zero_X_mul _
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, X_pow_dvd_iff.mp h _ hm, zero_mul]

private theorem order_test (u : PowerSeries R) (hu : u ≠ 0) (a : ℕ) :
    X ^ a ∣ u ↔ a ≤ u.order.toNat := by
  rw [X_pow_dvd_iff, ← nat_le_order_iff, ← ENat.natCast_le_natCast,
    ENat.natCast_toNat (order_eq_top.not.mpr hu)]

private theorem depth_exact (w : Fin n → PowerSeries R) (i j : Fin n)
    (hij : w i ≠ w j) (A : ℕ) (hA : (w i - w j).order.toNat ≤ A) :
    levelDepth X w A i j = (w i - w j).order.toNat := by
  have ht : (Icc 1 A).filter (fun a => X ^ a ∣ w i - w j) =
      Icc 1 (w i - w j).order.toNat := by
    ext a
    simp only [mem_filter, mem_Icc, order_test _ (sub_ne_zero.mpr hij)]
    omega
  rw [levelDepth, ht, Nat.card_Icc]
  omega

private theorem size_stable (w : Fin n → PowerSeries R) (hw : Function.Injective w)
    (A : ℕ) (hA : ∀ i j, (w i - w j).order.toNat ≤ A) (B : ℕ) (hB : A ≤ B) :
    clusterSize X w B = clusterSize X w A := by
  symm
  unfold clusterSize
  refine sum_subset (Icc_subset_Icc_right hB) ?_
  intro a ha hn
  have hgt : A < a := by simp only [mem_Icc] at ha hn; omega
  apply sum_eq_zero
  intro U hu
  obtain ⟨hu', hcard⟩ := mem_filter.mp hu
  obtain ⟨i, hi, j, hj, hne⟩ := one_lt_card.mp hcard
  obtain ⟨r, _, rfl⟩ := mem_image.mp hu'
  have hc : X ^ a ∣ w i - w j := by
    convert dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2 using 1
    ring
  exact (hgt.not_ge (((order_test _ (sub_ne_zero.mpr (hw.ne hne)) a).mp hc).trans (hA i j))).elim

/-- The untruncated local determinant estimate for distinct integral positions
and logarithmic velocities. The integer A already accounts for every
nonsingleton cluster at every depth. The factors 6, 2, 12 clear denominators. -/
public theorem series_cluster_estimate (w : Fin n → PowerSeries R) (hw : Function.Injective w)
    (p : Fin n → MvPolynomial (Fin 2) (PowerSeries R))
    (hp : ∀ s, ∀ m ∈ (p s).support, m 1 ≤ 1)
    (hdet : (Matrix.of fun i j =>
      MvPolynomial.eval ![w i, X * derivative (w i)] (p j)).det ≠ 0) :
    ∃ A : ℕ, (∀ B ≥ A, clusterSize X w B = clusterSize X w A) ∧
      6 * (∑ i, ∑ j : Fin n with i < j, (w i - w j).order.toNat) + 2 * clusterSize X w A ≤
        12 * (Matrix.of fun i j =>
          MvPolynomial.eval ![w i, X * derivative (w i)] (p j)).det.order.toNat := by
  let A := univ.sup fun i => univ.sup fun j => (w i - w j).order.toNat
  have hA (i j : Fin n) : (w i - w j).order.toNat ≤ A :=
    le_trans (le_sup (f := fun j => (w i - w j).order.toNat) (mem_univ j))
      (le_sup (f := fun i => univ.sup fun j => (w i - w j).order.toNat) (mem_univ i))
  refine ⟨A, size_stable w hw A hA, ?_⟩
  obtain ⟨hd, h⟩ := lemma_7_2_proved X w (fun i => X * derivative (w i))
    (fun a i j => log_velocity_congr a _ _) p hp A
  have he : (∑ i, ∑ j : Fin n with i < j, levelDepth X w A i j) =
      ∑ i, ∑ j : Fin n with i < j, (w i - w j).order.toNat :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj =>
      depth_exact w i j (hw.ne (mem_filter.mp hj).2.ne) A (hA i j)
  rw [he] at h
  exact h.trans (Nat.mul_le_mul_left _ ((order_test _ hdet _).mp hd))

end MortonSilverman
