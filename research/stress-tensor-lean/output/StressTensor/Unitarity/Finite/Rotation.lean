module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Integer frequencies of an orthogonal circle action. The real
spectral theorem for the squared generator reduces each orbit to two
rotating components, including a separate constant mode. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Real
open scoped RealInnerProductSpace

/-- An orthogonal circle action measured in the physical angle. -/
structure Rotation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : ℝ → E →ₗᵢ[ℝ] E
  X : E →ₗ[ℝ] E
  skew : ∀ u v : E, ⟪X u, v⟫ = -⟪u, X v⟫
  zero : ∀ u, U 0 u = u
  add : ∀ s t u, U (s+t) u = U s (U t u)
  period : ∀ u, U (2*π) u = u
  velocity : ∀ t u, HasDerivAt (fun a => U a u) (U t (X u)) t

namespace Rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Rotation E)

theorem fixed {u : E} (hu : R.X u = 0) (t : ℝ) : R.U t u = u := by
  have h (a : ℝ) : HasDerivAt (fun s => R.U s u) 0 a := by
    simpa [hu] using R.velocity a u
  exact (is_const_of_deriv_eq_zero (fun a => (h a).differentiableAt)
    (fun a => (h a).deriv) t 0).trans (R.zero u)

private theorem rotating_frame {u : E} {m : ℝ}
    (h : R.X (R.X u) = -(m ^ 2) • u) (t : ℝ) :
    (m * cos (m*t)) • R.U t u - sin (m*t) • R.U t (R.X u) = m • u := by
  let F := fun a : ℝ => (m * cos (m*a)) • R.U a u - sin (m*a) • R.U a (R.X u)
  have hd (a : ℝ) : HasDerivAt F 0 a := by
    have hm := (hasDerivAt_id' a).const_mul m
    have he := ((hm.cos.const_mul m).fun_smul (R.velocity a u)).fun_sub
      (hm.sin.fun_smul (R.velocity a (R.X u)))
    rw [h, map_smul] at he
    convert he using 1
    module
  have hh := is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt)
    (fun a => (hd a).deriv) t 0
  simpa only [F, mul_zero, cos_zero, sin_zero, R.zero, mul_one, zero_smul, sub_zero] using hh

/-- The frequency of a unit eigenvector of X² is exactly its angular speed. -/
theorem orbit {u : E} (h : R.X (R.X u) = -(‖R.X u‖ ^ 2) • u) (t : ℝ) :
    R.U t u = cos (‖R.X u‖ * t) • u + (sin (‖R.X u‖ * t) / ‖R.X u‖) • R.X u := by
  by_cases hz : R.X u = 0
  · simp [R.fixed hz, hz]
  have hm := norm_ne_zero_iff.mpr hz
  have he := congrArg (R.U t) (R.rotating_frame h (-t))
  rw [map_sub, map_smul, map_smul, map_smul, ← R.add, ← R.add, add_neg_cancel, R.zero, R.zero,
    mul_neg, cos_neg, sin_neg, neg_smul, sub_neg_eq_add] at he
  apply smul_right_injective E hm
  dsimp only
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hm]
  exact he.symm

theorem integral_frequency {u : E} (hu : ‖u‖ = 1)
    (h : R.X (R.X u) = -(‖R.X u‖ ^ 2) • u) :
    ∃ k : ℤ, (k : ℝ) = ‖R.X u‖ := by
  have ho : ⟪R.X u, u⟫ = 0 := by
    have ht := R.skew u u
    rw [real_inner_comm (R.X u) u] at ht
    linarith
  have he := congrArg (fun z => ⟪z, u⟫) (R.orbit h (2*π))
  simp only [R.period, inner_add_left, real_inner_smul_left, ho, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_zero, mul_one, add_zero] at he
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp he.symm
  exact ⟨k, mul_right_cancel₀ (mul_pos zero_lt_two pi_pos).ne' hk⟩

theorem symmetric_square : (R.X.comp R.X).IsSymmetric := by
  intro x y
  simp only [LinearMap.comp_apply]
  rw [R.skew, R.skew x (R.X y), neg_neg]

theorem square_of_eigen {u : E} (hu : ‖u‖ = 1) {ρ : ℝ}
    (h : R.X (R.X u) = ρ • u) : R.X (R.X u) = -(‖R.X u‖ ^ 2) • u := by
  have he := R.skew (R.X u) u
  rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hu, one_pow, mul_one] at he
  rw [h, he]

end Rotation
end StressTensor.Unitarity
end
