-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilverman.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

open Finset
/-! # Determinants of positions and velocities
Expand the transpose, so a monomial is a row. A row chosen at one step
has a single cluster as support. A nonzero determinant matches each point
with one such row, forcing distinct monomials within each cluster.
-/

namespace MortonSilverman

open scoped Classical Matrix

variable {ι κ R : Type*} [CommRing R]

private theorem quarter_step (n : ℕ) :
    (n + 1) ^ 2 / 4 = n ^ 2 / 4 + (n + 1) / 2 := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm]
    ring_nf
    omega
  · rw [hm]
    ring_nf
    omega

/-- The sum of the least n weights in 0,1,1,2,2,... is the integer part of n²/4. -/
private theorem min_weight (s : Finset ι) (p q : ι → ℕ)
    (hq : ∀ i ∈ s, q i ≤ 1) (hinj : Set.InjOn (fun i => (p i, q i)) s) :
    s.card ^ 2 / 4 ≤ ∑ i ∈ s, (p i + q i) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hpos := card_pos.mpr hs
    have heavy : ∃ i ∈ s, s.card / 2 ≤ p i + q i := by
      by_contra! h
      have hcard : s.card ≤ (range (s.card - 1)).card := by
        refine card_le_card_of_injOn (fun i => 2 * p i + q i) ?_ ?_
        · intro i hi
          exact mem_range.mpr (by dsimp; have := h i hi; omega)
        · intro i hi j hj heq
          apply hinj hi hj
          change 2 * p i + q i = 2 * p j + q j at heq
          have := hq i hi
          have := hq j hj
          exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      rw [card_range] at hcard
      omega
    obtain ⟨i, hi, hweight⟩ := heavy
    have hsum := ih _ (erase_ssubset hi)
      (fun j hj => hq j (mem_of_mem_erase hj)) (hinj.mono (erase_subset i s))
    have hcard : s.card = (s.erase i).card + 1 := by
      rw [card_erase_of_mem hi]
      omega
    rw [← add_sum_erase s _ hi, hcard, quarter_step, add_comm (p i + q i)]
    rw [hcard] at hweight
    exact Nat.add_le_add hsum hweight

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem matching (A : Matrix ι ι R) (hne : A.det ≠ 0) :
    ∃ σ : Equiv.Perm ι, ∀ i, A (σ i) i ≠ 0 := by
  rw [Matrix.det_apply'] at hne
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨σ, fun i hi => hσ ?_⟩
  rw [Finset.prod_eq_zero (f := fun j => A (σ j) j) (mem_univ i) hi, mul_zero]

private theorem cluster_weight (g : ι → κ) (x y : ι → R) (f : ι → κ × ℕ × ℕ)
    (hq : ∀ j, (f j).2.2 ≤ 1)
    (hne : (Matrix.of fun j i =>
      if g i = (f j).1 then x i ^ (f j).2.1 * y i ^ (f j).2.2 else (0 : R)).det ≠ 0) :
    ∑ b : κ, #{i | g i = b} ^ 2 / 4 ≤ ∑ j, ((f j).2.1 + (f j).2.2) := by
  obtain ⟨σ, hσ⟩ := matching _ hne
  have hs (i : ι) : g i = (f (σ i)).1 := by
    by_contra h
    exact hσ i (ite_eq_right h)
  have hf : Function.Injective f := by
    intro i j heq
    by_contra h
    exact hne (Matrix.det_zero_of_row_eq h (by funext k; simp only [Matrix.of_apply, heq]))
  rw [← Equiv.sum_comp σ (fun j => (f j).2.1 + (f j).2.2), ← sum_fiberwise univ g]
  refine sum_le_sum fun b _ => min_weight _ (fun i => (f (σ i)).2.1)
    (fun i => (f (σ i)).2.2) (fun i _ => hq _) ?_
  intro i hi j hj heq
  exact σ.injective (hf (Prod.ext (by rw [← hs, ← hs, (mem_filter.mp hi).2, (mem_filter.mp hj).2]) heq))


private def coeff (x y : κ → R) (a : κ → R) (m n : ℕ) (r : κ × ℕ × ℕ) : R :=
  a r.1 * (x r.1 ^ (m - r.2.1) * (m.choose r.2.1 : R)) *
    (y r.1 ^ (n - r.2.2) * (n.choose r.2.2 : R))

private def atom (g : ι → κ) (x y : ι → R) (r : κ × ℕ × ℕ) (i : ι) : R :=
  if g i = r.1 then x i ^ r.2.1 * y i ^ r.2.2 else 0

private def choices (κ : Type*) [Fintype κ] (m n : ℕ) : Finset (κ × ℕ × ℕ) :=
  univ ×ˢ range (m + 1) ×ˢ range (n + 1)

omit [Fintype ι] [DecidableEq ι] in
private theorem expand_row (π : R) (g : ι → κ) (x y : ι → R)
    (b c a : κ → R) (m n : ℕ) :
    (fun i => a (g i) * (π * x i + b (g i)) ^ m * (π * y i + c (g i)) ^ n) =
    ∑ r ∈ choices κ m n, fun i =>
      (coeff b c a m n r * π ^ (r.2.1 + r.2.2)) * atom g x y r i := by
  funext i
  rw [Finset.sum_apply, choices, sum_product, sum_eq_single (g i)]
  · rw [sum_product, add_pow, Finset.mul_sum, Finset.sum_mul, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [coeff, atom, ↓reduceIte, pow_add, mul_pow]
    ring
  · intro z _ hz
    simp [atom, Ne.symm hz]
  · simp

omit [Fintype κ] [DecidableEq κ] in
private theorem det_rows_sum (S : ι → Finset κ)
    (v : ι → κ → ι → R) :
    (Matrix.of fun j => ∑ r ∈ S j, v j r).det =
      ∑ f ∈ Fintype.piFinset S, (Matrix.of fun j => v j (f j)).det :=
  Matrix.detRowAlternating.toMultilinearMap.map_sum_finset v S

private theorem expansion_step (π : R) (g : ι → κ) (x y : ι → R)
    (b c : κ → R) (e : ℕ)
    (ih : ∀ (a : ι → κ → R) (m n : ι → ℕ), (∀ j, n j ≤ 1) →
      π ^ e ∣ (Matrix.of fun j i => a j (g i) * x i ^ m j * y i ^ n j).det)
    (a : ι → κ → R) (m n : ι → ℕ) (hn : ∀ j, n j ≤ 1) :
    π ^ ((∑ z : κ, #{i | g i = z} ^ 2 / 4) + e) ∣
      (Matrix.of fun j i => a j (g i) * (π * x i + b (g i)) ^ m j *
        (π * y i + c (g i)) ^ n j).det := by
  let S (j : ι) := choices κ (m j) (n j)
  let v (j : ι) (r : κ × ℕ × ℕ) (i : ι) :=
    (coeff b c (a j) (m j) (n j) r * π ^ (r.2.1 + r.2.2)) * atom g x y r i
  have eq (j : ι) := expand_row π g x y b c (a j) (m j) (n j)
  rw [funext eq]
  change _ ∣ (Matrix.of fun j => ∑ r ∈ S j, v j r).det
  rw [det_rows_sum S v]
  apply dvd_sum
  intro f hf
  have hq (j : ι) : (f j).2.2 ≤ 1 := by
    have hj := Fintype.mem_piFinset.mp hf j
    have h := mem_range.mp (mem_product.mp (mem_product.mp hj).2).2
    exact (Nat.le_of_lt_succ h).trans (hn j)
  let T := Matrix.of fun j i => atom g x y (f j) i
  let C (j : ι) := coeff b c (a j) (m j) (n j) (f j)
  have decomp : (Matrix.of fun j => v j (f j)).det =
      (∏ j, C j) * π ^ (∑ j, ((f j).2.1 + (f j).2.2)) * T.det := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← Matrix.det_mul_column]
    rfl
  rw [decomp]
  by_cases hz : T.det = 0
  · rw [hz, mul_zero]
    exact dvd_zero _
  have tail : π ^ e ∣ T.det := by
    have h := ih (fun j z => if z = (f j).1 then 1 else 0)
      (fun j => (f j).2.1) (fun j => (f j).2.2) hq
    simpa only [T, atom, ite_mul, one_mul, zero_mul] using h
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right
    (pow_dvd_pow π (cluster_weight g x y f hq hz)) _) tail

variable {n : ℕ}

private noncomputable def cell (π : R) (w : Fin n → R) (a : ℕ) (i : Fin n) :=
  univ.filter (fun j => π ^ a ∣ w i - w j)

private theorem cell_eq (π : R) (w : Fin n → R) (a : ℕ) (i j : Fin n) :
    cell π w a i = cell π w a j ↔ π ^ a ∣ w i - w j := by
  constructor
  · intro h
    have hj : j ∈ cell π w a i := by rw [h]; simp [cell]
    simpa [cell] using hj
  · intro h
    ext k
    simp only [cell, mem_filter, mem_univ, true_and]
    constructor
    · intro h'
      convert dvd_sub h' h using 1
      ring
    · intro h'
      convert dvd_add h h' using 1
      ring

private theorem fiber_cell (π : R) (w : Fin n → R) (a : ℕ) (U : Finset (Fin n))
    (hU : U ∈ levelClasses π w a) : univ.filter (fun i => cell π w a i = U) = U := by
  change U ∈ univ.image (cell π w a) at hU
  obtain ⟨j, _, rfl⟩ := mem_image.mp hU
  ext i
  rw [mem_filter, eq_comm (a := cell π w a i), cell_eq]
  simp only [cell, mem_filter]

private theorem cost_eq (π : R) (w : Fin n → R) (a : ℕ) :
    ∑ U ∈ levelClasses π w a, U.card ^ 2 / 4 =
      ∑ U : Finset (Fin n), #{i | cell π w a i = U} ^ 2 / 4 := by
  refine (sum_congr rfl (g := fun U => #{i | cell π w a i = U} ^ 2 / 4)
    (fun U hU => by rw [fiber_cell _ _ _ _ hU])).trans ?_
  refine sum_subset (subset_univ _) ?_
  intro U _ hu
  have he : univ.filter (fun i => cell π w a i = U) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi hi' => hu (mem_image.mpr ⟨i, hi, hi'⟩)
  simp [he]

section Digits

variable [Nonempty (Fin n)]

private noncomputable def rep (U : Finset (Fin n)) : Fin n :=
  if h : U.Nonempty then h.choose else Classical.arbitrary _

private theorem same_cell (π : R) (w : Fin n → R) (a : ℕ) (i : Fin n) :
    π ^ a ∣ w i - w (rep (cell π w a i)) := by
  have h : (cell π w a i).Nonempty := ⟨i, by simp [cell]⟩
  rw [rep, dite_eq_left h]
  exact (mem_filter.mp h.choose_spec).2

private theorem parent (π : R) (w : Fin n → R) (a : ℕ) (i : Fin n) :
    cell π w a (rep (cell π w (a + 1) i)) = cell π w a i := by
  symm
  exact (cell_eq ..).mpr ((pow_dvd_pow _ (Nat.le_succ a)).trans (same_cell ..))

private noncomputable def center (π : R) (w u : Fin n → R) (a : ℕ) (i : Fin n) :=
  if a = 0 then 0 else u (rep (cell π w a i))

private theorem residual (π : R) (w u : Fin n → R)
    (hu : ∀ a i j, π ^ a ∣ w i - w j → π ^ a ∣ u i - u j) (a : ℕ) :
    ∃ x : Fin n → R, ∀ i, u i = π ^ a * x i + center π w u a i := by
  have h (i : Fin n) : π ^ a ∣ u i - center π w u a i := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [center, ite_eq_right ha]
      exact hu _ _ _ (same_cell ..)
  choose x hx using h
  exact ⟨x, fun i => sub_eq_iff_eq_add.mp (hx i)⟩

/-- Choose the digits from the leaves toward the root. This avoids cancelling
powers of the uniformizer, even if the coefficient ring has zero divisors. -/
private theorem digit_step (π : R) (w u : Fin n → R)
    (hu : ∀ a i j, π ^ a ∣ w i - w j → π ^ a ∣ u i - u j) (a : ℕ)
    (x : Fin n → R) (hx : ∀ i, u i = π ^ (a + 1) * x i + center π w u (a + 1) i) :
    ∃ b : Finset (Fin n) → R, ∀ i,
      u i = π ^ a * (π * x i + b (cell π w (a + 1) i)) + center π w u a i := by
  obtain ⟨r, hr⟩ := residual π w u hu a
  refine ⟨fun U => r (rep U), fun i => ?_⟩
  have hb := hr (rep (cell π w (a + 1) i))
  simp only [center, parent] at hb
  rw [hx i]
  simp only [center, Nat.succ_ne_zero, ↓reduceIte, hb, pow_succ]
  ring

private theorem descend (π : R) (w y : Fin n → R)
    (hwy : ∀ a i j, π ^ a ∣ w i - w j → π ^ a ∣ y i - y j) (A d : ℕ) (hd : d ≤ A) :
    ∃ x z : Fin n → R,
      (∀ i, w i = π ^ d * x i + center π w w d i) ∧
      (∀ i, y i = π ^ d * z i + center π w y d i) ∧
      ∀ (a : Fin n → Finset (Fin n) → R) (m l : Fin n → ℕ), (∀ j, l j ≤ 1) →
      π ^ (∑ k ∈ Icc (d+1) A, ∑ U ∈ levelClasses π w k, U.card ^ 2 / 4) ∣
        (Matrix.of fun j i => a j (cell π w d i) * x i ^ m j * z i ^ l j).det := by
  induction hd using Nat.decreasingInduction with
  | self =>
    obtain ⟨x, hx⟩ := residual π w w (fun _ _ _ => id) A
    obtain ⟨z, hz⟩ := residual π w y hwy A
    exact ⟨x, z, hx, hz, fun _ _ _ _ => by simp⟩
  | of_succ d hd ih =>
    obtain ⟨x, z, hx, hz, hdet⟩ := ih
    obtain ⟨b, hb⟩ := digit_step π w w (fun _ _ _ => id) d x hx
    obtain ⟨c, hc⟩ := digit_step π w y hwy d z hz
    refine ⟨_, _, hb, hc, fun a m l hl => ?_⟩
    have step : Icc (d+1) A = insert (d+1) (Icc (d+1+1) A) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [step, sum_insert (by simp), cost_eq]
    have h := expansion_step π (cell π w (d + 1)) x z b c _ hdet
      (fun j U => a j (cell π w d (rep U))) m l hl
    simpa only [parent] using h

end Digits

private theorem eval_rows (w y : Fin n → R) (p : Fin n → MvPolynomial (Fin 2) R) :
    (Matrix.of fun i j => MvPolynomial.eval ![w i, y i] (p j))ᵀ =
    Matrix.of fun j => ∑ r ∈ (p j).support, fun i =>
      (p j).coeff r * w i ^ r 0 * y i ^ r 1 := by
  ext j i
  simp only [Matrix.transpose_apply, Matrix.of_apply, MvPolynomial.eval_eq', Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc, Finset.sum_apply]

/-- Integral evaluations of polynomials linear in the second variable
acquire the full cluster contribution from every level up to A. -/
public theorem cluster_det_dvd_proved (π : R) (w y : Fin n → R)
    (hwy : ∀ a i j, π ^ a ∣ w i - w j → π ^ a ∣ y i - y j)
    (p : Fin n → MvPolynomial (Fin 2) R)
    (hp : ∀ s, ∀ m ∈ (p s).support, m 1 ≤ 1) (A : ℕ) :
    π ^ (clusterWeight π w A) ∣ (Matrix.of fun i j => MvPolynomial.eval ![w i, y i] (p j)).det := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => simp [clusterWeight, levelClasses]
  | inr h =>
    obtain ⟨x, z, hx, hz, hdet⟩ := descend π w y hwy A 0 (Nat.zero_le _)
    have ex : w = x := funext fun i => by simpa [center] using hx i
    have ez : y = z := funext fun i => by simpa [center] using hz i
    subst x z
    rw [← Matrix.det_transpose, eval_rows, det_rows_sum]
    apply dvd_sum
    intro f hf
    exact hdet (fun j _ => (p j).coeff (f j)) (fun j => f j 0) (fun j => f j 1)
      (fun j => hp j _ (Fintype.mem_piFinset.mp hf j))

private theorem level_pairs (π : R) (w : Fin n → R) (a : ℕ) :
    ∑ i, ∑ j : Fin n with i < j, (if π ^ a ∣ w i - w j then 1 else 0 : ℕ) =
      ∑ U ∈ levelClasses π w a, U.card.choose 2 := by
  have h (i : Fin n) :
      ∑ j : Fin n with i < j, (if π ^ a ∣ w i - w j then 1 else 0 : ℕ) =
        ∑ j ∈ cell π w a i, (if i < j then 1 else 0 : ℕ) := by
    simp only [cell, sum_filter]
    exact sum_congr rfl fun j _ => by split_ifs <;> rfl
  simp_rw [h]
  have hm : Set.MapsTo (cell π w a) ↑(univ : Finset (Fin n)) ↑(levelClasses π w a) :=
    fun _ hi => mem_image_of_mem (cell π w a) hi
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun U hU => ?_
  calc
    _ = ∑ i ∈ univ.filter (fun i => cell π w a i = U), ∑ j ∈ U,
        (if i < j then 1 else 0 : ℕ) := by
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = U.card.choose 2 := by
      rw [fiber_cell π w a U hU, ← Finset.card_product_filter_lt]
      simp only [Finset.card_filter, sum_product]

private theorem pairs_sum (π : R) (w : Fin n → R) (A : ℕ) :
    ∑ i, ∑ j : Fin n with i < j, levelDepth π w A i j =
      ∑ a ∈ Icc 1 A, ∑ U ∈ levelClasses π w a, U.card.choose 2 := by
  simp only [levelDepth, Finset.card_filter, ← level_pairs π w]
  rw [sum_comm (s := Icc 1 A)]
  exact sum_congr rfl fun i _ => sum_comm

private theorem excess (n : ℕ) :
    6 * n.choose 2 + 2 * (if 2 ≤ n then n else 0) ≤ 12 * (n ^ 2 / 4) := by
  rw [Nat.choose_two_right]
  by_cases h : 2 ≤ n
  · rw [ite_eq_left h]
    rw [Nat.mul_sub, mul_one, ← sq]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm]
      ring_nf
      have : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
      omega
    · rw [hm] at h ⊢
      ring_nf at h ⊢
      omega
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> decide

/-- Pair depths account for half the Vandermonde order. Every nonsingleton
cluster contributes at least a further sixth of its size. -/
public theorem lemma_7_2_proved (π : R) (w y : Fin n → R)
    (hwy : ∀ a i j, π ^ a ∣ w i - w j → π ^ a ∣ y i - y j)
    (p : Fin n → MvPolynomial (Fin 2) R)
    (hp : ∀ s, ∀ m ∈ (p s).support, m 1 ≤ 1) (A : ℕ) :
    π ^ (clusterWeight π w A) ∣ (Matrix.of fun i j => MvPolynomial.eval ![w i, y i] (p j)).det ∧
      6 * (∑ i, ∑ j : Fin n with i < j, levelDepth π w A i j) + 2 * clusterSize π w A ≤
        12 * clusterWeight π w A := by
  refine ⟨cluster_det_dvd_proved π w y hwy p hp A, ?_⟩
  rw [pairs_sum, clusterSize, clusterWeight]
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun a _ => sum_le_sum fun U _ => excess U.card

end MortonSilverman
