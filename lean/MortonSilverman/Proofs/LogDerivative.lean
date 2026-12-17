-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-! # Local coordinates for logarithmic velocities -/

namespace MortonSilverman

open PowerSeries

/-- The logarithmic derivation preserves the filtration by powers of X. -/
public theorem sec7_derivative_dvd_proved {R : Type*} [CommRing R] (a : ℕ) (f : PowerSeries R)
    (h : PowerSeries.X ^ a ∣ f) : PowerSeries.X ^ a ∣ PowerSeries.X * d⁄dX f := by
  rw [X_pow_dvd_iff] at h ⊢
  intro m hm
  cases m with
  | zero => exact coeff_zero_X_mul _
  | succ k => rw [coeff_succ_X_mul, coeff_derivative, h _ hm, zero_mul]

/-- The velocity of the rescaled tail includes the weight of the removed power. -/
public theorem sec7_rescaled_velocity_proved {R : Type*} [CommRing R] (a : ℕ) (W : PowerSeries R) :
    PowerSeries.X * d⁄dX (PowerSeries.X ^ a * W) =
      PowerSeries.X ^ a * ((a : PowerSeries R) * W + PowerSeries.X * d⁄dX W) := by
  rw [Derivation.leibniz, derivative_pow, derivative_X, smul_eq_mul, smul_eq_mul]
  cases a with
  | zero => simp
  | succ a =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

end MortonSilverman
