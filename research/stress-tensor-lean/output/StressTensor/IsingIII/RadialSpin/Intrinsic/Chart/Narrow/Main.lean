module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Narrow.Basic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Mass.Main

/-! The masses tend to the conformal factors of the original points.
Their positivity on a tail suffices for normalized ordered windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling UniqueCFT.GNS.Spectrum.Wick
open StressTensor.IsingIII.DoubleCone
open scoped Topology

variable {x : Point 2} {f g : ℕ → RealTest}

theorem k_mass_tendsto (Δ : ℝ) (hx : x ≠ ex) (hf : Joint.Pinches x f)
    (_hg : ∀ᶠ n in atTop, tsupport ⇑(g n) ⊆ k '' tsupport ⇑(f n))
    (he : ∀ᶠ n in atTop, ∀ y, y ≠ ex → g n (k y) = euclideanScale y ^ (Δ - 3) * f n y) :
    Tendsto (fun n => ∫ z, g n z) atTop (𝓝 (euclideanScale x ^ Δ)) :=
  k_mass_limit Δ hx hf he

theorem k_mass_eventually_pos (Δ : ℝ) (hx : x ≠ ex) (hf : Joint.Pinches x f)
    (hg : ∀ᶠ n in atTop, tsupport ⇑(g n) ⊆ k '' tsupport ⇑(f n))
    (he : ∀ᶠ n in atTop, ∀ y, y ≠ ex → g n (k y) = euclideanScale y ^ (Δ - 3) * f n y) :
    ∀ᶠ n in atTop, 0 < ∫ z, g n z :=
  (k_mass_tendsto Δ hx hf hg he).eventually_const_lt
    (Real.rpow_pos_of_pos (euclideanScale_pos hx) _)

theorem k_narrow (Δ : ℝ) (hx : x ≠ ex) (hf : Joint.Pinches x f)
    (hg : ∀ᶠ n in atTop, tsupport ⇑(g n) ⊆ k '' tsupport ⇑(f n))
    (he : ∀ᶠ n in atTop, ∀ y, y ≠ ex → g n (k y) = euclideanScale y ^ (Δ - 3) * f n y) :
    Joint.Pinches (theta (k x)) (fun n => timeMirror.pull ((∫ z, g n z)⁻¹ • g n)) :=
  k_narrow_of_positive Δ hx hf hg he (k_mass_eventually_pos Δ hx hf hg he)

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
