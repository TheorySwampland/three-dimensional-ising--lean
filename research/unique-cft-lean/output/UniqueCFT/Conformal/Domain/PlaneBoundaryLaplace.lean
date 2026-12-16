module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryLaplaceShift
public import UniqueCFT.Conformal.Domain.PlaneBoundaryLaplaceSlice
public import UniqueCFT.Conformal.Domain.PlaneBoundaryCone
import Mathlib.Tactic.Ring

/-! The inserted ordered word has the Fourier representation given by
one spatial slice between the two positive-energy damping factors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

private theorem insertion_damping (c b t x y : ℝ) :
    damping c (x+y) * damping t x * damping b y =
      damping (c+t) (x+y) * damping (b-t) y := by
  simp only [damping, ← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_sub]
  congr 1
  ring

theorem insert_laplace {m : ℕ} {b c : ℝ} {g : RealTest} (hb : 0 < b) (hc : 0 < c)
    (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hs : ∀ x ∈ tsupport (g : Point 2 → ℝ), x 0 ∈ Set.Ioo 0 b)
    (v : OrderedTest m) {ψ : Test 2 m} (hψ : Matches (orderedSource v) ψ)
    (f : RealTest) (s : ℝ) (ρ : ℝ → ℝ)
    (he : ∀ x, g x = ρ (x 0) * f (x + (s - x 0) • Diamond.time))
    {ξ : Config 2 (m+1)} (hξ : PositiveMomenta ξ) :
    section43FourierLaplaceIntegral 2 (m+1)
      ⟨(orderedSource (shiftWord hc.le (insertWord hb hg hs v))).f,
        (orderedSource (shiftWord hc.le (insertWord hb hg hs v))).ordered⟩ (momenta ξ) =
      ∫ τ : ℝ, (ρ τ : ℂ) * insertFrequency f s (c + τ) (b - τ) ψ ξ := by
  rw [shifted_insert_laplace hb hc hg hs v hψ hξ, pointLaplace_slices g hg,
    ← integral_mul_const, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun τ => ?_
  simp only [insertFrequency, spatial_at_time he, ← insertion_damping]
  ring

end UniqueCFT.GNS.Spectrum.Wick
end
