module

public import StressTensor.Affine.Rotated.Fixed
public import StressTensor.Affine.Rotated.Full
public import StressTensor.Affine.Comparison

/-! The moving truncation uses the same physical cube as the central
experiment, including its orientation and its closed outer boundary. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open Exchange (Reading)
open Filter

namespace Frame

variable {s : ℕ} (f : Frame s) (ν : CriticalState) (A : Tensor) (ρ : RealTest)

def cropped (M : ℕ) (i : Site) :=
  f.anchored ν (translate i (domain f.U 0 s (2*M) M)) i A

def cut (R : ℝ) (G : Reading) (M : ℕ) := probe ν ρ R s G (f.cropped ν A M)

theorem cropped_shift (M : ℕ) (i : Site) :
    f.cropped ν A M i =
      shiftReading i (f.anchored ν (domain f.U 0 s (2*M) M) 0 A) :=
  (f.anchored_shift ν _ i A).symm

theorem cut_eq (R : ℝ) (G : Reading) (M : ℕ) :
    f.cut ν A ρ R G M = probe ν ρ R s G
      (fun i => shiftReading i (f.anchored ν (domain f.U 0 s (2*M) M) 0 A)) := by
  unfold cut
  exact congrArg (probe ν ρ R s G) (funext (f.cropped_shift ν A M))

end Frame

def CutComparison (ν : CriticalState) (ρ : RealTest) (A : Tensor) (ε η κ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ s : ℕ in atTop,
    ∀ R : ℝ, Odd s → 64*(s:ℝ) ≤ R → R/s ≤ (s:ℝ)^ε → (s:ℝ)/R ≤ c →
    ∀ M : ℕ, 4 ≤ M → (s:ℝ)*M ≤ R/16 →
    ∀ (f : Frame s) T, Outside R T → ∀ G, SpinLocal T G →
    |f.cut ν A ρ R G M - Affine.cut ν ρ A G R s M| ≤
      C * (((s:ℝ)/R)^η + (R/s)^7 * (s:ℝ)^(-κ) + (R/s)^3 * (M:ℝ)^(-(N:ℝ))) * size ν G

end StressTensor.Affine.Rotated
end
