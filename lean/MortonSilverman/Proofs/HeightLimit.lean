-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilverman.Proofs.RatMapCount
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Height limits for a uniform one-step estimate
The construction uses only a self-map, a real-valued function, and a
bound on the defect in its scaling law. No positivity assumption on
the real-valued function is needed.
-/

namespace MortonSilverman

open Filter Topology

variable {Y : Type*}

private theorem height_step (f : Y → Y) (h : Y → ℝ) (d C : ℝ) (hd : 1 < d)
    (hstep : ∀ y, |h (f y) - d * h y| ≤ C) (x : Y) (n : ℕ) :
    dist (h (f^[n] x) / d ^ n) (h (f^[n+1] x) / d ^ (n+1)) ≤ C / d * (d⁻¹) ^ n := by
  have hd0 : 0 < d := by linarith
  rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', pow_succ]
  have e : h (f (f^[n] x)) / (d ^ n * d) - h (f^[n] x) / d ^ n =
      (h (f (f^[n] x)) - d * h (f^[n] x)) / (d ^ n * d) := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < d ^ n * d)]
  refine (div_le_div_of_nonneg_right (hstep _) (by positivity : 0 ≤ d ^ n * d)).trans_eq ?_
  rw [inv_pow]
  field_simp

/-- A scaling function must vanish at each point of every finite orbit. -/
public theorem height_zero_on_finite_orbit (f : Y → Y) (H : Y → ℝ) (d : ℝ)
    (hd : 1 < d) (heq : ∀ y, H (f y) = d * H y) (x : Y) (hf : (orbit f x).Finite) :
    ∀ i, H (f^[i] x) = 0 := by
  have power (i : ℕ) : H (f^[i] x) = d ^ i * H x := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', heq, ih, pow_succ', mul_assoc]
  obtain ⟨i, j, hij, _, h⟩ := sec11_exists_iterate_eq_proved f x _ hf le_rfl
  have hx : H x = 0 := by
    by_contra hn
    have hc := congrArg H h
    rw [power, power] at hc
    exact (pow_lt_pow_right₀ hd hij).ne (mul_right_cancel₀ hn hc)
  intro i
  rw [power, hx, mul_zero]

/-- The one-step height error implies convergence, the quantitative tail
bound, the exact scaling law and vanishing along preperiodic orbits. -/
public theorem height_limit_of_step (f : Y → Y) (h : Y → ℝ) (d C : ℝ)
    (hd : 1 < d) (hstep : ∀ y, |h (f y) - d * h y| ≤ C) :
    ∃ H : Y → ℝ,
      (∀ x, Tendsto (fun n : ℕ => h (f^[n] x) / d ^ n) atTop (𝓝 (H x))) ∧
      (∀ x (n : ℕ), |h (f^[n] x) / d ^ n - H x| ≤ C / ((d - 1) * d ^ n)) ∧
      (∀ x, H (f x) = d * H x) ∧
      (∀ x, (orbit f x).Finite → ∀ i, H (f^[i] x) = 0) := by
  have hd0 : 0 < d := by linarith
  have hr : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  have hc (x : Y) : CauchySeq (fun n : ℕ => h (f^[n] x) / d ^ n) :=
    cauchySeq_of_le_geometric _ _ hr (height_step f h d C hd hstep x)
  choose H hH using fun x => cauchySeq_tendsto_of_complete (hc x)
  have heq (x : Y) : H (f x) = d * H x := by
    apply tendsto_nhds_unique (hH _)
    have ht := ((hH x).comp (tendsto_add_atTop_nat 1)).const_mul d
    refine ht.congr fun n => ?_
    simp only [Function.comp_apply, Function.iterate_succ_apply, pow_succ]
    field_simp
  refine ⟨H, hH, ?_, heq, height_zero_on_finite_orbit f H d hd heq⟩
  intro x n
  rw [← Real.dist_eq]
  have hb := dist_le_of_le_geometric_of_tendsto _ _ hr (height_step f h d C hd hstep x) (hH x) n
  refine hb.trans_eq ?_
  have h1 : 0 < d - 1 := by linarith
  rw [inv_pow, show 1 - d⁻¹ = (d - 1) / d by field_simp]
  field_simp

end MortonSilverman
