module

public import StressTensor.Ward.Test

/-! A radial cutoff with a fixed annulus and local constancy up to
both boundary spheres. Its derivatives live strictly between them. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

structure Cutoff (χ : RealTest) : Prop where
  compact : HasCompactSupport (χ : Point 2 → ℝ)
  one : ∀ x, radius x ≤ 1/8 → (χ : Point 2 → ℝ) =ᶠ[𝓝 x] fun _ => 1
  zero : ∀ x, 1/4 ≤ radius x → (χ : Point 2 → ℝ) =ᶠ[𝓝 x] fun _ => 0
  radial : ∀ x y, radius x = radius y → χ x = χ y

variable {χ : RealTest}

theorem outside_partial {x : Point 2} {c : ℝ}
    (h : (χ : Point 2 → ℝ) =ᶠ[𝓝 x] fun _ => c) (i : Fin 3) :
    x ∉ tsupport ⇑(partialTest i χ) := by
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [h.eventuallyEq_nhds] with y hy
  rw [Ward.partial_apply, hy.fderiv_eq, fderiv_const_apply, zero_apply]
  rfl

theorem Cutoff.support (h : Cutoff χ) (i : Fin 3) :
    tsupport ⇑(partialTest i χ) ⊆ {x | 1/8 < radius x ∧ radius x < 1/4} := by
  intro x hx
  exact ⟨lt_of_not_ge fun h₁ => outside_partial (h.one x h₁) i hx,
    lt_of_not_ge fun h₂ => outside_partial (h.zero x h₂) i hx⟩

end StressTensor.IsingIII.RadialSpin.Odd
