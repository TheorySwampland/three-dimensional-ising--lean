module

public import StressTensor.Ward.Balance
public import StressTensor.Affine.Window
public import StressTensor.Lower.Radial.Transport

/-! One physical affine experiment. For a stress window separated
from the magnetic probes, the noise has already been integrated out.
The score and the spin product refer to exactly the same translate. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Mixing
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (coarseSide coarseCutoff)
open scoped Topology

variable {m : ℕ}

def shift (d : Point 2) (f : RealTest) : RealTest := f.compSubConstCLM ℝ (-d)

@[simp] theorem shift_apply (d : Point 2) (f : RealTest) (x : Point 2) :
    shift d f x = f (x+d) := by
  rw [shift, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

def moveTest (x : Point 2) (r : ℝ) (ρ : RealTest) : RealTest :=
  Lower.Radial.transport 3 x r ρ

theorem moveTest_apply (x : Point 2) {r : ℝ} (hr : 0 < r) (ρ : RealTest) (y : Point 2) :
    moveTest x r ρ y = ρ (r • y + x) := by
  rw [moveTest, Lower.Radial.transport_apply _ _ hr, sub_self, Real.rpow_zero,
    inv_one, one_mul]

/-- An unprojected affine measurement, valid for arbitrary support.
No magnetic test is removed here. -/
def raw (ν : CriticalState) (z : ℝ → NormalizationFactor) (H : Point 2 → Tensor)
    (f : Fin m → RealTest) (s : ℕ) (M a : ℝ) : ℝ :=
  ∑' o : Site, ∫ σ, shiftReading o (Affine.fixed ν s M (H (latticePoint a o))) σ *
    Unit.magnetic z f a⁻¹ σ ∂ν.val.toMeasure

/-- The multiplier lets one rescale the physical experiment without
changing the sequence of discrete cutoff boxes. -/
def sweep (ν : CriticalState) (z : ℝ → NormalizationFactor) (H : Point 2 → Tensor)
    (f : Fin m → RealTest) (b ω : ℝ) (x : ℝ × ℝ) : ℝ :=
  raw ν z H f (coarseSide x.1 x.2⁻¹) (b * coarseCutoff ω x.1) x.2

def reading (ν : CriticalState) (z : ℝ → NormalizationFactor) : Ward.Reading :=
  fun _ H f => limUnder Ward.scales (sweep ν z (Ward.project H) f 1 (1/2))

def Separated (H : Point 2 → Tensor) (f : Fin m → RealTest) : Prop :=
  ∀ x ∈ tsupport H, ∀ i, ∀ y ∈ tsupport ⇑(f i), x ≠ y

end StressTensor.Experiment
end
