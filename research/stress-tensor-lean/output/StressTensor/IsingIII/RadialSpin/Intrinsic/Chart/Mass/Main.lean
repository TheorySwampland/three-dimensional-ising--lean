module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Mass.Volume
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Mass.Limit

/-! Exact mass of the transformed test and the limit of these masses
along shrinking unit windows on either side of the sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.DoubleCone
open scoped Topology

theorem k_mass (Δ : ℝ) {f g : RealTest} (_hf : HasCompactSupport ⇑f)
    (_hp : ex ∉ tsupport ⇑f) (_hg : tsupport ⇑g ⊆ k '' tsupport ⇑f)
    (he : ∀ x, x ≠ ex → g (k x) = euclideanScale x ^ (Δ - 3) * f x) :
    (∫ y, g y) = ∫ x, euclideanScale x ^ Δ * f x :=
  k_mass_of_apply Δ he

theorem k_mass_limit (Δ : ℝ) {x : Point 2} {f g : ℕ → RealTest}
    (hx : x ≠ ex) (hf : Joint.Pinches x f)
    (he : ∀ᶠ n in atTop, ∀ y, y ≠ ex →
      g n (k y) = euclideanScale y ^ (Δ - 3) * f n y) :
    Tendsto (fun n => ∫ y, g n y) atTop (𝓝 (euclideanScale x ^ Δ)) := by
  refine (k_weight_limit Δ hx hf).congr' ?_
  filter_upwards [he] with n hn
  exact (k_mass_of_apply Δ (f := f n) (g := g n) hn).symm

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
