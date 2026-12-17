-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card

/-!
# Definitions for "The geometric Morton–Silverman conjecture for rational maps"

* `RatMapP1 k`: a rational map of the projective line over a field `k`, given by a homogeneous
  lift — two binary forms of one degree with no common zero other than the origin — and its
  action `RatMapP1.toFun` on `ℙ k (Fin 2 → k)`.
* `orbit f x`: the forward orbit `{f^[i] x : i ≥ 0}` of a self-map.
* The cluster data of the proof of Lemma 7.2 for points `w : Fin n → R` of a commutative ring
  and an element `π`: the classes at level `a` (`levelClasses`), the cluster weight
  `∑ ⌊n_U² / 4⌋` (`clusterWeight`), the pair depth (`levelDepth`, the paper's `λ_v` in an
  integral chart, truncated at level `A`) and the cluster size `B_v(I)` (`clusterSize`).
-/

@[expose] public section

namespace MortonSilverman

open scoped LinearAlgebra.Projectivization

/-- Evaluating a homogeneous polynomial of degree `n` at `t • v` multiplies the value by `t ^ n`. -/
theorem eval_smul_of_isHomogeneous {k σ : Type*} [CommSemiring k] [Fintype σ]
    {φ : MvPolynomial σ k} {n : ℕ} (hφ : φ.IsHomogeneous n) (t : k) (v : σ → k) :
    MvPolynomial.eval (t • v) φ = t ^ n * MvPolynomial.eval v φ := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = n := by
    have h := hφ (MvPolynomial.mem_support_iff.mp hm)
    rw [← h, Finsupp.weight_apply]
    simp [Finsupp.sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [hdeg]
  ring

/-- A rational map of the projective line over a field `k`: a homogeneous lift `F = (F 0, F 1)`
of binary forms, both homogeneous of degree `deg`, with no common zero other than the origin. -/
structure RatMapP1 (k : Type*) [Field k] where
  /-- The degree of the map. -/
  deg : ℕ
  /-- The two coordinate forms of the homogeneous lift. -/
  F : Fin 2 → MvPolynomial (Fin 2) k
  /-- Both forms are homogeneous of degree `deg`. -/
  homog : ∀ i, (F i).IsHomogeneous deg
  /-- The forms have no common zero other than the origin. -/
  noCommonZero : ∀ v : Fin 2 → k, v ≠ 0 → ∃ i, MvPolynomial.eval v (F i) ≠ 0

namespace RatMapP1

variable {k : Type*} [Field k]

/-- The value of the homogeneous lift at a vector. -/
def lift (f : RatMapP1 k) (v : Fin 2 → k) : Fin 2 → k := fun i => MvPolynomial.eval v (f.F i)

theorem lift_ne_zero (f : RatMapP1 k) {v : Fin 2 → k} (hv : v ≠ 0) : f.lift v ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := f.noCommonZero v hv
  exact hi (congrFun h i)

theorem lift_smul (f : RatMapP1 k) (t : k) (v : Fin 2 → k) :
    f.lift (t • v) = t ^ f.deg • f.lift v := by
  funext i
  simp [lift, eval_smul_of_isHomogeneous (f.homog i)]

/-- The action of a rational map on the projective line `ℙ k (Fin 2 → k)`. -/
def toFun (f : RatMapP1 k) : ℙ k (Fin 2 → k) → ℙ k (Fin 2 → k) :=
  Projectivization.lift
    (fun v => Projectivization.mk k (f.lift v.1) (f.lift_ne_zero v.2))
    (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ t hab
      simp only at hab
      subst hab
      have ht : t ≠ 0 := by rintro rfl; simp at ha
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨t ^ f.deg, by rw [f.lift_smul]⟩)

end RatMapP1

/-- The forward orbit `{f^[i] x : i ≥ 0}` of a point under a self-map. -/
def orbit {X : Type*} (f : X → X) (x : X) : Set X := Set.range fun i : ℕ => f^[i] x

section Cluster

open scoped Classical

variable {R : Type*} [CommRing R]

/-- The classes at level `a` of the points `w`: two indices lie in one class when their points
agree modulo `π ^ a` (paper §7, "group the indices ... by congruence of the `w_i` modulo
`π^a`"). -/
noncomputable def levelClasses (π : R) {n : ℕ} (w : Fin n → R) (a : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.image fun r => Finset.univ.filter fun s => π ^ a ∣ w r - w s

/-- The cluster weight `∑_{1 ≤ a ≤ A} ∑_U ⌊n_U ^ 2 / 4⌋` over the classes `U` at each level
(singleton classes contribute `⌊1/4⌋ = 0`). -/
noncomputable def clusterWeight (π : R) {n : ℕ} (w : Fin n → R) (A : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 1 A, ∑ U ∈ levelClasses π w a, U.card ^ 2 / 4

/-- The number of levels `1 ≤ a ≤ A` at which the points `w i` and `w j` agree modulo `π ^ a`;
for a discrete valuation this is `min A (ord (w i - w j))`, the paper's common length
`λ_v(z_i, z_j)` in an integral chart, truncated at level `A`. -/
noncomputable def levelDepth (π : R) {n : ℕ} (w : Fin n → R) (A : ℕ) (i j : Fin n) : ℕ :=
  ((Finset.Icc 1 A).filter fun a => π ^ a ∣ w i - w j).card

/-- The paper's `B_v(I) = ∑_{a ≥ 1} ∑_{U at level a, n_U ≥ 2} n_U`, truncated at level `A`. -/
noncomputable def clusterSize (π : R) {n : ℕ} (w : Fin n → R) (A : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 1 A, ∑ U ∈ (levelClasses π w a).filter (fun U => 2 ≤ U.card), U.card

end Cluster

end MortonSilverman
