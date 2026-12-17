-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilverman.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max

/-!
# Paper §8: discarding indices and selecting a vanishing functional

* `sec8_discard_count_proved`: indices with more than `t` incident pairs, times `t + 1`, are at
  most the number of pairs (sum the fibres of the first projection).
* `sec8_selection_proved`: take a pairwise-compatible, linearly independent `S ⊆ Rset` of maximal
  size. It has fewer than `l` elements, so a nonzero functional kills its span. Every index
  compatible with all of `S` lies in that span (by maximality); the rest are incompatible with
  some `s ∈ S`, and there are at most `|S| m ≤ (l - 1) m` of them.
-/

namespace MortonSilverman

open scoped Classical

/-- §8 discard count: each discarded index carries at least `t + 1` pairs of `inc`. -/
public theorem sec8_discard_count_proved {N : ℕ} (inc : Finset (Fin N × Fin N)) (t : ℕ) :
    (Finset.univ.filter fun i => t < (inc.filter fun e => e.1 = i).card).card * (t + 1) ≤
      inc.card := by
  have hfib : inc.card = ∑ i : Fin N, (inc.filter fun e => e.1 = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_coe.2 (Finset.mem_univ e.1))
  rw [hfib, ← smul_eq_mul, ← Finset.sum_const]
  calc ∑ _i ∈ Finset.univ.filter (fun i => t < (inc.filter fun e => e.1 = i).card), (t + 1)
      ≤ ∑ i ∈ Finset.univ.filter (fun i => t < (inc.filter fun e => e.1 = i).card),
          (inc.filter fun e => e.1 = i).card :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
    _ ≤ ∑ i : Fin N, (inc.filter fun e => e.1 = i).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)

/-- A span of fewer than `finrank` vectors is killed by a nonzero functional. -/
private theorem exists_dual_of_card_lt {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {N : ℕ} (v : Fin N → V) (S : Finset (Fin N))
    (hS : S.card < Module.finrank E V) :
    ∃ φ : Module.Dual E V, φ ≠ 0 ∧
      Submodule.span E (v '' (S : Set (Fin N))) ≤ LinearMap.ker φ := by
  apply Submodule.exists_le_ker_of_lt_top
  refine lt_top_iff_ne_top.2 fun htop => ?_
  have hle : Module.finrank E (Submodule.span E (v '' (S : Set (Fin N)))) ≤ S.card := by
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card (R := E) (S.image v)).trans Finset.card_image_le
  rw [htop, finrank_top] at hle
  omega

/-- Pairwise compatibility of a finite set of indices. -/
private def PairCompat {N : ℕ} (compat : Fin N → Fin N → Prop) (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → compat i j

/-- Adding an index compatible with every member keeps a set pairwise compatible. -/
private theorem pairCompat_insert {N : ℕ} {compat : Fin N → Fin N → Prop}
    (hsymm : ∀ i j, compat i j → compat j i) {S : Finset (Fin N)} {i : Fin N}
    (hS : PairCompat compat S) (hi : ∀ s ∈ S, compat s i) :
    PairCompat compat (insert i S) := by
  intro a ha b hb hab
  rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
  · exact absurd rfl hab
  · exact hsymm _ _ (hi b hb')
  · exact hi a ha'
  · exact hS a ha' b hb' hab

/-- §8 selection: a nonzero functional vanishes on all but `(l - 1) m` indices of `Rset`. -/
public theorem sec8_selection_proved {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {N l m : ℕ} (v : Fin N → V) (hdim : Module.finrank E V = l)
    (compat : Fin N → Fin N → Prop) (hsymm : ∀ i j, compat i j → compat j i)
    (Rset : Finset (Fin N))
    (hinc : ∀ i ∈ Rset, (Finset.univ.filter fun j => ¬ compat i j).card ≤ m)
    (hno : ∀ S ⊆ Rset, S.card = l → (∀ i ∈ S, ∀ j ∈ S, i ≠ j → compat i j) →
      ¬ LinearIndependent E (fun i : S => v i)) :
    ∃ φ : Module.Dual E V, φ ≠ 0 ∧
      Rset.card - (l - 1) * m ≤ (Rset.filter fun i => φ (v i) = 0).card := by
  -- the admissible sets: pairwise compatible, linearly independent subsets of `Rset`
  set P : Finset (Finset (Fin N)) := Rset.powerset.filter fun S =>
    PairCompat compat S ∧ LinearIndepOn E v (S : Set (Fin N)) with hP
  have hmemP : ∀ S, S ∈ P ↔ S ⊆ Rset ∧ PairCompat compat S ∧
      LinearIndepOn E v (S : Set (Fin N)) := fun S => by
    rw [hP, Finset.mem_filter, Finset.mem_powerset]
  have hemp : (∅ : Finset (Fin N)) ∈ P := by
    refine (hmemP ∅).2 ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i), ?_⟩
    rw [Finset.coe_empty]
    exact linearIndepOn_empty E v
  obtain ⟨S, hSP, hSmax⟩ := Finset.exists_max_image P Finset.card ⟨∅, hemp⟩
  obtain ⟨hSR, hScomp, hSli⟩ := (hmemP S).1 hSP
  have hSli' : LinearIndependent E (fun i : S => v i) := hSli
  have hSlt : S.card < l := by
    have hle := hSli'.fintype_card_le_finrank
    rw [Fintype.card_coe, hdim] at hle
    exact lt_of_le_of_ne hle fun h => hno S hSR h hScomp hSli'
  obtain ⟨φ, hφ, hker⟩ := exists_dual_of_card_lt v S (hdim ▸ hSlt)
  -- an index compatible with all of `S` lies in the span, by maximality
  have hspan : ∀ i ∈ Rset, (∀ s ∈ S, compat s i) →
      v i ∈ Submodule.span E (v '' (S : Set (Fin N))) := by
    intro i hiR hi
    by_cases hiS : i ∈ S
    · exact Submodule.subset_span (Set.mem_image_of_mem v (Finset.mem_coe.2 hiS))
    by_contra hvi
    have hT : insert i S ∈ P := by
      refine (hmemP _).2 ⟨Finset.insert_subset hiR hSR, pairCompat_insert hsymm hScomp hi, ?_⟩
      rw [Finset.coe_insert]
      exact hSli.insert hvi
    have hcard := hSmax _ hT
    rw [Finset.card_insert_of_notMem hiS] at hcard
    omega
  -- the indices where `φ` does not vanish are incompatible with some member of `S`
  have hsub : (Rset.filter fun i => ¬ φ (v i) = 0) ⊆
      S.biUnion fun s => Finset.univ.filter fun j => ¬ compat s j := by
    intro i hi
    obtain ⟨hiR, hφi⟩ := Finset.mem_filter.1 hi
    by_contra hnot
    refine hφi (hker (hspan i hiR fun s hs => ?_))
    by_contra hcs
    exact hnot (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨Finset.mem_univ i, hcs⟩⟩)
  have hbad : (Rset.filter fun i => ¬ φ (v i) = 0).card ≤ (l - 1) * m := by
    calc (Rset.filter fun i => ¬ φ (v i) = 0).card
        ≤ (S.biUnion fun s => Finset.univ.filter fun j => ¬ compat s j).card :=
          Finset.card_le_card hsub
      _ ≤ S.card * m := Finset.card_biUnion_le_card_mul _ _ _ fun s hs => hinc s (hSR hs)
      _ ≤ (l - 1) * m := Nat.mul_le_mul_right _ (by omega)
  refine ⟨φ, hφ, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := Rset) fun i => φ (v i) = 0
  omega

end MortonSilverman
