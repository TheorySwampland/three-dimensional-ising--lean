module

public import UniqueCFT.Lattice.Fusion.Leg.Dose
public import UniqueCFT.Lattice.Signed.SinhApproximation

/-! A single magnetic probe, read either as a finite array of edge
couplings or through the full critical spin law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D (CriticalState NormalizationTest RealTest Site spinValue)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box)
open Mixing

def boxDose (ν : CriticalState) (p : NormalizationTest) (n : ℕ) (f : RealTest)
    (N : ℕ) (i : ↥(box N)) := dose ν p n f i.val

theorem boxDose_nonneg (ν : CriticalState) (p : NormalizationTest) {l r : ℝ} {f : RealTest}
    (hf : WindowTest l r f) (n N : ℕ) : 0 ≤ boxDose ν p n f N :=
  fun i => dose_nonneg ν p hf n i.val

def sinhLeg (ν : CriticalState) (p : NormalizationTest) (n : ℕ) (f : RealTest) (z : Site) :=
  (∫ σ, spinValue σ z * sinhReading ν p n f σ ∂ν.val.toMeasure) /
    (∫ σ, coshReading ν p n f σ ∂ν.val.toMeasure)

end UniqueCFT.Fusion
end
