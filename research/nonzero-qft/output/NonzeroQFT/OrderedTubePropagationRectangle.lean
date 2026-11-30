module

public import NonzeroQFT.AngularRectangle
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! The angular rectangle estimate for holomorphic functions with values in a complex normed
space. -/

@[expose] public section
namespace NonzeroQFT

open Set

/-- A smaller bound on the real edge propagates to the closure of the rectangle with the
same harmonic exponent as in the scalar estimate. -/
theorem norm_le_of_angular_rectangle_vector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a T freq A M : ℝ}
    (hT : 0 < T) (hfreq : 0 < freq) (hangle : freq * a = Real.pi / 2)
    (hA : 0 ≤ A) {F : ℂ → E} (hF : DiffContOnCl ℂ F (angularRectangle a T))
    (hedge : ∀ z ∈ frontier (angularRectangle a T), ‖F z‖ ≤ M)
    (hbottom : ∀ z ∈ frontier (angularRectangle a T), z.im = 0 →
      ‖F z‖ ≤ M * Real.exp (-A))
    {z : ℂ} (hz : z ∈ closure (angularRectangle a T)) :
    ‖F z‖ ≤ M * Real.exp (-(A * (Real.cos (freq * z.re) *
      Real.sinh (freq * (T - z.im)) / Real.sinh (freq * T)))) := by
  obtain ⟨φ, hφ, hφz⟩ := exists_dual_vector'' ℂ (F z)
  have hscalar : DiffContOnCl ℂ (fun w => φ (F w)) (angularRectangle a T) :=
    ⟨φ.differentiable.comp_differentiableOn hF.differentiableOn,
      φ.continuous.comp_continuousOn hF.continuousOn⟩
  have hcontract (w : ℂ) : ‖φ (F w)‖ ≤ ‖F w‖ :=
    (φ.le_opNorm (F w)).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
  simpa [hφz] using
    norm_le_of_angular_rectangle hT hfreq hangle hA hscalar
      (fun w hw => (hcontract w).trans (hedge w hw))
      (fun w hw h0 => (hcontract w).trans (hbottom w hw h0)) hz

end NonzeroQFT
end
