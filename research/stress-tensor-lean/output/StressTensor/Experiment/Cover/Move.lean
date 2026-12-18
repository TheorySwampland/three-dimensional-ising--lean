module

public import StressTensor.Experiment.Cover.Split
public import StressTensor.Experiment.Basic

/-! Simultaneously move the stress and all magnetic windows to unit
coordinates. The stress weight carries no power of the scale; each
magnetic test keeps its prescribed conformal amplitude. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Cover

open QFTInfra.Foundation Metric QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Lower.Radial (transport transport_apply)

variable {m : ℕ} {f : Fin m → RealTest} {r : ℝ} {c : Point 2} {ρ : RealTest}

/-- Exact support transport, including the boundary. -/
theorem transport_support (Δ : ℝ) (c : Point 2) (hr : 0 < r) (ρ : RealTest) :
    tsupport ⇑(transport Δ c r ρ) = (fun y => r • y + c) ⁻¹' tsupport ⇑ρ := by
  let e : Point 2 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  let g := e.toHomeomorph.trans (Homeomorph.addRight c)
  have hs : Function.support ⇑(transport Δ c r ρ) = Function.support (⇑ρ ∘ ⇑g) := by
    ext x
    have hp := (inv_pos.mpr (Real.rpow_pos_of_pos hr (Δ-3))).ne'
    rw [Function.mem_support,Function.mem_support,transport_apply Δ c hr]
    change (r ^ (Δ-3))⁻¹ * ρ (r • x + c) ≠ 0 ↔ ρ (r • x + c) ≠ 0
    simp [hp]
  rw [show tsupport ⇑(transport Δ c r ρ) = tsupport (⇑ρ ∘ ⇑g) from congrArg closure hs,
    tsupport_comp_eq_preimage]
  rfl

theorem transport_compact (Δ : ℝ) (c : Point 2) (hr : 0 < r)
    (hρ : HasCompactSupport ⇑ρ) : HasCompactSupport ⇑(transport Δ c r ρ) := by
  let e : Point 2 ≃L[ℝ] Point 2 := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  let g := e.toHomeomorph.trans (Homeomorph.addRight c)
  rw [HasCompactSupport,transport_support Δ c hr]
  exact g.isCompact_preimage.mpr hρ.isCompact

theorem move_inner (hr : 0 < r) (h : ∀ x ∈ tsupport ⇑ρ, ‖x-c‖ < r / 8) :
    ∀ y ∈ tsupport ⇑(moveTest c r ρ), ‖y‖ < 1 / 8 := by
  intro y hy
  rw [moveTest, transport_support _ _ hr] at hy
  have hh := h _ hy
  change ‖r • y + c - c‖ < r / 8 at hh
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hr.le] at hh
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith only [hh]

theorem transport_outer (Δ : ℝ) (hr : 0 < r)
    (h : ∀ x ∈ tsupport ⇑ρ, r / 2 < ‖x-c‖) :
    ∀ y ∈ tsupport ⇑(transport Δ c r ρ), 1 / 2 < ‖y‖ := by
  intro y hy
  rw [transport_support _ _ hr] at hy
  have hh := h _ hy
  change r / 2 < ‖r • y + c - c‖ at hh
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hr.le] at hh
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith only [hh]

namespace Patch

variable (P : Patch f)

theorem move_compact : HasCompactSupport ⇑(moveTest P.c P.r P.ρ) :=
  transport_compact 3 P.c P.pos P.compact

theorem move_inner : ∀ x ∈ tsupport ⇑(moveTest P.c P.r P.ρ), ‖x‖ < 1 / 8 :=
  Cover.move_inner P.pos P.inner

theorem move_outer (Δ : ℝ) (i : Fin m) :
    ∀ x ∈ tsupport ⇑(transport Δ P.c P.r (f i)), 1 / 2 < ‖x‖ :=
  transport_outer Δ P.pos (P.outer i)

theorem move_family (Δ : ℝ) (hf : IsCompactFamily f) :
    IsCompactFamily (fun i => transport Δ P.c P.r (f i)) :=
  fun i => transport_compact Δ P.c P.pos (hf i)

theorem move_valid :
    IsTensorTest (fun x => moveTest P.c P.r P.ρ x • P.A) :=
  Mollifier.weight_test P.symm ((moveTest P.c P.r P.ρ).smooth ⊤) P.move_compact

theorem move_apply (y : Point 2) :
    moveTest P.c P.r P.ρ y • P.A = P.test (P.r • y + P.c) := by
  rw [moveTest_apply _ P.pos,test]

theorem move_separated (Δ : ℝ) :
    Separated (fun x => moveTest P.c P.r P.ρ x • P.A)
      (fun i => transport Δ P.c P.r (f i)) := by
  intro x hx i y hy he
  have hi := P.move_inner x (Mollifier.weight_support P.A _ hx)
  have ho := P.move_outer Δ i y hy
  rw [he] at hi
  linarith only [hi,ho]

end Patch

end StressTensor.Experiment.Cover
end
