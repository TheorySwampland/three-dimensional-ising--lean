module

public import UniqueCFT.Lattice.Loop.ForceWork

/-! A single calibrated near-diagonal radius law is sufficient. The
tests, time samples and exceptional sets all refer to the original
critical-plane profile. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Filter Set MeasureTheory QFTModel.Ising3D Entropy.Sweep

/-- The uniform transfer on each of a cofinal family of fixed bands.
All constants may change when the opening changes. -/
def Calibrated (ν : CriticalState) (P : AngularProfile) (χ : ℝ × ℝ → ℝ) : Prop :=
  ∃ᶠ i in atTop, ∃ a c E L, RadiusWindow P a c E L ∧
    ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)), ContactBound ν P χ β a c E L

variable {ν : CriticalState} {P : AngularProfile} {χ : ℝ × ℝ → ℝ} {B C : ℝ}

theorem Calibrated.bands (h : Calibrated ν P χ) (hc : SectorTest P χ B)
    (hf : ForceControl (planeForce ν) P.η C)
    (g : Shoulder.Balance (planeEntropy ν) P.η) (hη : P.η ≤ Real.pi / 2) :
    ∃ᶠ i in atTop, Nonempty (AnchoredBand ν P (planeForce ν) χ (pairWork ν (P.scale i)) i) := by
  apply h.mono
  rintro i ⟨a,c,E,L,hw,hu⟩
  have hi := P.admissible i
  have hh := pairWork_control ν g hη hi P.a P.b
  exact fixedWing_band_of_bound ν g hc hf (hi.2.trans hη) hw
    (hh.mono fun _ hz => hz.1.trans hz.2.1)
    (hh.mono fun _ hz _ _ => hz.2.1) hu

end UniqueCFT.Selection.Loop
end
