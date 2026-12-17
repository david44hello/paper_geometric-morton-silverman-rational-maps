-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilverman.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace MortonSilverman

open scoped LinearAlgebra.Projectivization Classical
open Finset Polynomial

/-! # Counting projective points of bounded orbit size -/

/-- A repetition among the first T+1 iterates of a point of orbit size at most T. -/
public theorem sec11_exists_iterate_eq_proved {X : Type*} (f : X → X) (x : X) (T : ℕ)
    (hfin : (orbit f x).Finite) (hT : (orbit f x).ncard ≤ T) :
    ∃ i j, i < j ∧ j ≤ T ∧ f^[i] x = f^[j] x := by
  rw [Set.ncard_eq_toFinset_card _ hfin] at hT
  have ht : hfin.toFinset.card < (range (T + 1)).card := by rw [card_range]; omega
  obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to ht
    (f := fun i => f^[i] x) (fun i _ => hfin.mem_toFinset.mpr ⟨i, rfl⟩)
  rcases hij.lt_or_gt with h | h
  · exact ⟨i, j, h, Nat.le_of_lt_succ (mem_range.mp hj), he⟩
  · exact ⟨j, i, h, Nat.le_of_lt_succ (mem_range.mp hi), he.symm⟩

/-- Sum the bounds for all pairs of distinct iterates. -/
public theorem sec11_sum_le_proved (d T : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ Finset.range (T + 1), ∑ i ∈ Finset.range j, (d ^ i + d ^ j) ≤ 2 * T ^ 2 * d ^ T := by
  rw [sum_range_succ', sum_range_zero, add_zero]
  calc
    _ ≤ ∑ _j ∈ range T, T * (d ^ T + d ^ T) := by
      refine sum_le_sum fun j hj => ?_
      have hj' : j + 1 ≤ T := mem_range.mp hj
      calc
        _ ≤ ∑ _i ∈ range (j + 1), (d ^ T + d ^ T) := by
          exact sum_le_sum fun i hi => Nat.add_le_add
            (Nat.pow_le_pow_right hd ((mem_range.mp hi).le.trans hj'))
            (Nat.pow_le_pow_right hd hj')
        _ ≤ T * (d ^ T + d ^ T) := by
          rw [sum_const, card_range, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hj'
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

section Projective

variable {k : Type*} [Field k]

/-- Substitute two univariate polynomials into a binary form. -/
private noncomputable def binarySub (P : Fin 2 → k[X]) (F : MvPolynomial (Fin 2) k) : k[X] :=
  ∑ m ∈ F.support, C (F.coeff m) * ((P 0) ^ m 0 * (P 1) ^ m 1)

private theorem eval_binarySub (P : Fin 2 → k[X]) (F : MvPolynomial (Fin 2) k) (x : k) :
    (binarySub P F).eval x = MvPolynomial.eval (fun r => (P r).eval x) F := by
  simp only [binarySub, eval_finsetSum, eval_mul, eval_C, eval_pow, MvPolynomial.eval_eq',
    Fin.prod_univ_two]

private theorem binary_degree {F : MvPolynomial (Fin 2) k} {d : ℕ}
    (hF : F.IsHomogeneous d) (m : Fin 2 →₀ ℕ) (hm : m ∈ F.support) :
    m 0 + m 1 = d := by
  have h := hF (MvPolynomial.mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  simp

private theorem substitution_bounds (P : Fin 2 → k[X]) {F : MvPolynomial (Fin 2) k}
    {d D : ℕ} (hF : F.IsHomogeneous d) (hP : ∀ r, (P r).natDegree ≤ D) :
    (binarySub P F).natDegree ≤ d * D ∧
      (binarySub P F).coeff (d * D) = MvPolynomial.eval (fun r => (P r).coeff D) F := by
  have hpow (r : Fin 2) (e : ℕ) : ((P r) ^ e).natDegree ≤ e * D :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hP r))
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [← binary_degree hF m hm, add_mul]
    exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
      (Nat.add_le_add (hpow 0 _) (hpow 1 _)))
  · rw [binarySub, finsetSum_coeff, MvPolynomial.eval_eq']
    refine sum_congr rfl fun m hm => ?_
    rw [← binary_degree hF m hm, add_mul, coeff_C_mul,
      coeff_mul_add_eq_of_natDegree_le (hpow 0 _) (hpow 1 _),
      coeff_pow_of_natDegree_le (hP 0), coeff_pow_of_natDegree_le (hP 1), Fin.prod_univ_two]

/-- Dehomogenized lifts of the iterates, starting with the pair (X,1). -/
private noncomputable def iterPair (f : RatMapP1 k) : ℕ → Fin 2 → k[X]
  | 0 => ![X, 1]
  | n + 1 => fun r => binarySub (iterPair f n) (f.F r)

private theorem eval_iter (f : RatMapP1 k) (n : ℕ) (x : k) :
    (fun r => (iterPair f n r).eval x) = f.lift^[n] ![x, 1] := by
  induction n with
  | zero => funext r; fin_cases r <;> simp [iterPair]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext r
    exact eval_binarySub _ _ _

private theorem iter_bounds (f : RatMapP1 k) (n : ℕ) :
    (∀ r, (iterPair f n r).natDegree ≤ f.deg ^ n) ∧
    (fun r => (iterPair f n r).coeff (f.deg ^ n)) = f.lift^[n] ![1, 0] := by
  induction n with
  | zero =>
    constructor
    · intro r; fin_cases r <;> simp [iterPair]
    · funext r; fin_cases r <;> simp [iterPair, coeff_one]
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih.2]
    exact ⟨fun r => (substitution_bounds _ (f.homog r) ih.1).1,
      funext fun r => (substitution_bounds _ (f.homog r) ih.1).2⟩

private theorem lift_iter_ne_zero (f : RatMapP1 k) (n : ℕ) {v : Fin 2 → k} (hv : v ≠ 0) :
    f.lift^[n] v ≠ 0 := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact f.lift_ne_zero ih

private theorem mk_iter (f : RatMapP1 k) (n : ℕ) {v : Fin 2 → k} (hv : v ≠ 0) :
    f.toFun^[n] (Projectivization.mk k v hv) =
      Projectivization.mk k (f.lift^[n] v) (lift_iter_ne_zero f n hv) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change Projectivization.mk k (f.lift (f.lift^[n] v)) (f.lift_ne_zero (lift_iter_ne_zero f n hv)) = _
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, Function.iterate_succ_apply']⟩

private theorem affine_ne (x : k) : (![x, 1] : Fin 2 → k) ≠ 0 := by
  intro h
  simpa using congrFun h 1

private theorem infinity_ne : (![1, 0] : Fin 2 → k) ≠ 0 := by
  intro h
  simpa using congrFun h 0

private noncomputable def affine (x : k) : ℙ k (Fin 2 → k) :=
  Projectivization.mk k ![x, 1] (affine_ne x)

private noncomputable def infinity (k : Type*) [Field k] : ℙ k (Fin 2 → k) :=
  Projectivization.mk k ![1, 0] infinity_ne

private theorem charts (x : ℙ k (Fin 2 → k)) : x = infinity k ∨ ∃ t, x = affine t := by
  induction x with
  | h v hv =>
    by_cases h : v 1 = 0
    · left
      exact (Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr
        ⟨v 0, by funext r; fin_cases r <;> simp [h]⟩
    · right
      refine ⟨v 0 / v 1, (Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr ⟨v 1, ?_⟩⟩
      funext r
      fin_cases r <;> simp [mul_div_cancel₀ _ h]

private theorem proportional (f : RatMapP1 k) (i j : ℕ) (v : Fin 2 → k) (hv : v ≠ 0)
    (h : f.toFun^[i] (Projectivization.mk k v hv) =
         f.toFun^[j] (Projectivization.mk k v hv)) :
    f.lift^[i] v 0 * f.lift^[j] v 1 - f.lift^[i] v 1 * f.lift^[j] v 0 = 0 := by
  rw [mk_iter, mk_iter, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨t, ht⟩ := h
  rw [← ht]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem iter_coprime [IsAlgClosed k] (f : RatMapP1 k) (n : ℕ) :
    IsCoprime (iterPair f n 0) (iterPair f n 1) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k]
  intro x
  by_contra! h
  have hne := lift_iter_ne_zero f n (affine_ne x)
  rw [← eval_iter] at hne
  apply hne
  funext r
  fin_cases r
  · exact h.1
  · exact h.2

private theorem factor_degree {A B P Q : k[X]} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hpq : IsCoprime P Q) (he : A * Q = B * P) : P.natDegree ≤ A.natDegree := by
  by_cases ha : A = 0
  · have hb := hAB.resolve_left (not_not.mpr ha)
    rw [ha, zero_mul] at he
    rw [(mul_eq_zero.mp he.symm).resolve_left hb, ha]
  · exact natDegree_le_of_dvd
      (hpq.dvd_of_dvd_mul_left (by rw [mul_comm Q, he]; exact dvd_mul_left _ _)) ha

private noncomputable def cross (f : RatMapP1 k) (i j : ℕ) : k[X] :=
  iterPair f i 0 * iterPair f j 1 - iterPair f i 1 * iterPair f j 0

/-- The two dehomogenized pairs cannot be proportional. Coprimality
would force the higher iterate to have the smaller degree bound, so both
of its coordinates would vanish at infinity. -/
private theorem cross_ne [IsAlgClosed k] (f : RatMapP1 k) (hd : 2 ≤ f.deg)
    {i j : ℕ} (hij : i < j) : cross f i j ≠ 0 := by
  intro hz
  have he := sub_eq_zero.mp hz
  have hi := (iter_coprime f i).ne_zero_or_ne_zero
  have hj := iter_coprime f j
  have hdeg (r : Fin 2) : (iterPair f j r).natDegree ≤ (iterPair f i r).natDegree := by
    fin_cases r
    · exact factor_degree hi hj he
    · exact factor_degree hi.symm hj.symm he.symm
  have hn := lift_iter_ne_zero f j infinity_ne
  rw [← (iter_bounds f j).2] at hn
  exact hn (funext fun r => coeff_eq_zero_of_natDegree_lt
    (((hdeg r).trans ((iter_bounds f i).1 r)).trans_lt (Nat.pow_lt_pow_right hd hij)))

private theorem cross_bound (f : RatMapP1 k) (i j : ℕ) :
    (cross f i j).natDegree ≤ f.deg ^ i + f.deg ^ j := by
  have hi := (iter_bounds f i).1
  have hj := (iter_bounds f j).1
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (hi 0) (hj 1)))
    (natDegree_mul_le.trans (Nat.add_le_add (hi 1) (hj 0))))

private theorem root_of_affine (f : RatMapP1 k) (i j : ℕ) (x : k)
    (h : f.toFun^[i] (affine x) = f.toFun^[j] (affine x)) :
    (cross f i j).IsRoot x := by
  have hp := proportional f i j _ (affine_ne x) h
  rw [← eval_iter, ← eval_iter] at hp
  rw [IsRoot.def, cross, eval_sub, eval_mul, eval_mul]
  exact hp

/-- A solution at infinity forces the top coefficient to vanish. It uses
one unit of the total degree bound instead of adding an extra solution. -/
private theorem coeff_at_infinity (f : RatMapP1 k) (i j : ℕ)
    (h : f.toFun^[i] (infinity k) = f.toFun^[j] (infinity k)) :
    (cross f i j).coeff (f.deg ^ i + f.deg ^ j) = 0 := by
  have hi := iter_bounds f i
  have hj := iter_bounds f j
  have hp := proportional f i j _ infinity_ne h
  rw [← hi.2, ← hj.2] at hp
  rw [cross, coeff_sub, coeff_mul_add_eq_of_natDegree_le (hi.1 0) (hj.1 1),
    coeff_mul_add_eq_of_natDegree_le (hi.1 1) (hj.1 0)]
  exact hp

/-- The coincidence locus of two different iterates has at most the sum
of their degrees many geometric points. -/
public theorem sec11_card_solutions_le_proved {k : Type*} [Field k] [IsAlgClosed k] (f : RatMapP1 k)
    (hd : 2 ≤ f.deg) {i j : ℕ} (hij : i < j) :
    {x | f.toFun^[i] x = f.toFun^[j] x}.Finite ∧
      {x | f.toFun^[i] x = f.toFun^[j] x}.ncard ≤ f.deg ^ i + f.deg ^ j := by
  let S := {x | f.toFun^[i] x = f.toFun^[j] x}
  let roots := (cross f i j).roots.toFinset.image affine
  have hn := cross_ne f hd hij
  have hb := cross_bound f i j
  have hcard : roots.card ≤ (cross f i j).natDegree :=
    card_image_le.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  have hcover (x : ℙ k (Fin 2 → k)) (hx : x ∈ S) : x = infinity k ∨ x ∈ roots := by
    rcases charts x with h | ⟨t, rfl⟩
    · exact Or.inl h
    · exact Or.inr (mem_image.mpr ⟨t, Multiset.mem_toFinset.mpr
        ((mem_roots hn).mpr (root_of_affine f i j t hx)), rfl⟩)
  by_cases hi : infinity k ∈ S
  · have hlt : (cross f i j).natDegree < f.deg ^ i + f.deg ^ j := by
      apply lt_of_le_of_ne hb
      intro he
      have hc := coeff_at_infinity f i j hi
      rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hc
      exact hn hc
    have hs : S ⊆ ↑(insert (infinity k) roots) :=
      fun x hx => mem_insert.mpr (hcover x hx)
    have hfin := (insert (infinity k) roots).finite_toSet
    refine ⟨hfin.subset hs, (Set.ncard_le_ncard hs hfin).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact (card_insert_le _ _).trans (by omega)
  · have hs : S ⊆ ↑roots := fun x hx =>
      (hcover x hx).resolve_left (fun h => hi (h ▸ hx))
    refine ⟨roots.finite_toSet.subset hs, (Set.ncard_le_ncard hs roots.finite_toSet).trans ?_⟩
    rw [Set.ncard_coe_finset]
    exact hcard.trans hb

end Projective

private theorem count_union {α β : Type*} (s : Finset α) (U : α → Set β) (b : α → ℕ)
    (h : ∀ i ∈ s, (U i).Finite ∧ (U i).ncard ≤ b i) :
    (⋃ i ∈ s, U i).Finite ∧ (⋃ i ∈ s, U i).ncard ≤ ∑ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hf, hn⟩ := h i (mem_insert_self _ _)
    obtain ⟨hs, hb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [Finset.set_biUnion_insert, sum_insert hi]
    exact ⟨hf.union hs, (Set.ncard_union_le _ _).trans (Nat.add_le_add hn hb)⟩

/-- Uniform count from a uniform bound on finite orbits, including the tails. -/
public theorem theoremA_count_of_orbit_bound_proved {k : Type*} [Field k] [IsAlgClosed k] (f : RatMapP1 k)
    (hd : 2 ≤ f.deg) (T : ℕ) (P : Set (ℙ k (Fin 2 → k)))
    (hP : ∀ x ∈ P, (orbit f.toFun x).Finite ∧ (orbit f.toFun x).ncard ≤ T) :
    P.Finite ∧ P.ncard ≤ 2 * T ^ 2 * f.deg ^ T := by
  let U (j i : ℕ) := {x | f.toFun^[i] x = f.toFun^[j] x}
  have hcover : P ⊆ ⋃ j ∈ range (T+1), ⋃ i ∈ range j, U j i := by
    intro x hx
    obtain ⟨i, j, hij, hj, he⟩ := sec11_exists_iterate_eq_proved f.toFun x T
      (hP x hx).1 (hP x hx).2
    exact Set.mem_iUnion₂.mpr ⟨j, mem_range.mpr (by omega),
      Set.mem_iUnion₂.mpr ⟨i, mem_range.mpr hij, he⟩⟩
  obtain ⟨hf, hc⟩ := count_union (range (T+1)) (fun j => ⋃ i ∈ range j, U j i)
    (fun j => ∑ i ∈ range j, (f.deg ^ i + f.deg ^ j)) fun j _ =>
      count_union (range j) (U j) (fun i => f.deg ^ i + f.deg ^ j)
        fun _ hi => sec11_card_solutions_le_proved f hd (mem_range.mp hi)
  exact ⟨hf.subset hcover, (Set.ncard_le_ncard hcover hf).trans
    (hc.trans (sec11_sum_le_proved f.deg T (by omega)))⟩

end MortonSilverman
