module

public import StressTensor.Local.Fourier.Stein
import StressTensor.Affine.Move

/-! The sine score of any finite real projection is identically zero
by reversal of the original spins. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open scoped RealInnerProductSpace

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (v : Affine.Space D)

theorem affine_cos :
    (∫ y, Affine.score ν D b u γ y * Real.cos ⟪y,v⟫
      ∂reportLaw (Affine.prior ν D) (Affine.signal D b)) =
      -Real.exp (-‖v‖ ^ 2 / 2) * ∫ σ, Real.sin ⟪v,Affine.rawSignal D b σ⟫ *
        ⟪v,Affine.rawDirection D b u γ σ⟫ ∂ν.val.toMeasure := by
  simpa only [zero_add] using affine_phase ν D b u γ v 0

theorem affine_sin :
    (∫ y, Affine.score ν D b u γ y * Real.sin ⟪y,v⟫
      ∂reportLaw (Affine.prior ν D) (Affine.signal D b)) = 0 := by
  let F (σ : SpinConfiguration) := -Real.cos ⟪v,Affine.rawSignal D b σ⟫ *
    ⟪v,Affine.rawDirection D b u γ σ⟫
  have hl : SpinLocal (Affine.stencil D) F := by
    intro σ τ h
    simp only [F, Affine.direction_reads D b u γ σ τ h, Affine.signal_reads D b σ τ
      (fun i hi => h i (Affine.mem_stencil D hi))]
  have hr := Affine.reversal_covariance ν b u γ D
  have hodd (σ : SpinConfiguration) : F (fun z => !(σ z)) = - F σ := by
    unfold F
    rw [hr.sig, hr.dir]
    change -Real.cos ⟪v,-Affine.rawSignal D b σ⟫ * ⟪v,-Affine.rawDirection D b u γ σ⟫ = _
    rw [inner_neg_right, inner_neg_right, Real.cos_neg, mul_neg]
  have hi := hr.spin hl
  simp only [hodd, integral_neg] at hi
  have hzero : (∫ σ, F σ ∂ν.val.toMeasure) = 0 := by linarith only [hi]
  have hp := affine_phase ν D b u γ v (-(Real.pi/2))
  simp only [neg_add_eq_sub, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at hp
  exact hp.trans ((congrArg (_ * ·) hzero).trans (mul_zero _))

end StressTensor.Local.Fourier
end
