module

public import StressTensor.Local.RotatedWindow.Geometry
public import StressTensor.Affine.Rotated.Cut
import StressTensor.Local.Bare

/-! Stationarity puts both finite cut readings at the origin, with the exterior field shifted by the actual lattice center. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedWindow

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Native.Cut
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ}

open Native.Fourier (UnitTest reflected)
open Affine.Rotated (Frame)
open UniqueCFT.Mixing (SpinLocal shiftReading)

variable (ν : CriticalState) (z : ℝ → NormalizationFactor) (d : Stage)
    (M : ℕ) (F : ∀ n, Frame (d.s n)) (u : Point 2) (A : Tensor) (f : UnitTest)

def response (H : ℕ → SpinConfiguration → ℝ) (f : UnitTest) (n : ℕ) (i : Site) : ℝ :=
  ∫ σ, H n σ * d.sensor z false f.val n (fun j => σ (j-i)) ∂ν.val.toMeasure

theorem shifted (H : ℕ → SpinConfiguration → ℝ)
    (hl : ∀ n, ∃ D, SpinLocal D (H n)) (n : ℕ) :
    window d (response ν z d H f) n =
      Affine.probe ν (Bump.φ 1) (d.R n) (d.s n) (d.sensor z false f.val n)
        (fun i => shiftReading i (H n)) := by
  obtain ⟨D,hD⟩ := hl n
  unfold window weighted Affine.probe
  refine congrArg ((d.s n : ℝ)^(-3:ℝ) * ·) (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨T,hT⟩ := bare_cosine_local z (d.pos n) f.property.1 i
  exact congrArg (_ * ·)
    (Embedding.translate_pair (H := d.sensor z false f.val n) ν i hD hT)

def oriented (n : ℕ) :=
  (F n).anchored ν (Affine.Rotated.domain (householder u) 0 (d.s n) (2*M) M) 0
    (transform (householder u) A)

def standard (n : ℕ) := Affine.affineIncrement ν (d.s n) (M:ℝ) A

theorem oriented_cut (hF : ∀ n, (F n).U = householder u) (n : ℕ) :
    window d (response ν z d (oriented ν d M F u A) f) n =
      (F n).cut ν (transform (householder u) A) (Bump.φ 1) (d.R n)
        (d.sensor z false f.val n) M := by
  rw [shifted ν z d f (oriented ν d M F u A)
    (fun k => ⟨_, (F k).anchored_local ν _ _ _⟩),
    Frame.cut_eq, hF]
  rfl

theorem standard_cut (hM : d.M = (M:ℝ)) (n : ℕ) :
    window d (response ν z d (standard ν d M A) f) n =
      Affine.cut ν (Bump.φ 1) A (d.sensor z false f.val n) (d.R n) (d.s n) d.M := by
  rw [shifted ν z d f (standard ν d M A)
    (fun k => ⟨_, Affine.increment_local _ _ _ _⟩), hM]
  simp only [Affine.cut, standard, Affine.increment_shift]
  rfl

theorem cosine_of_matched (hM : d.M = (M:ℝ)) (hF : ∀ n, (F n).U = householder u)
    (hp : Matched d u (response ν z d (oriented ν d M F u A) f)
      (response ν z d (standard ν d M A) (reflected u f))) :
    Tendsto (fun n => (F n).cut ν (transform (householder u) A) (Bump.φ 1) (d.R n)
        (d.sensor z false f.val n) M -
      Affine.cut ν (Bump.φ 1) A (d.sensor z false (reflected u f).val n)
        (d.R n) (d.s n) d.M) atTop (𝓝 0) := by
  refine hp.transfer.congr fun n => ?_
  rw [oriented_cut ν z d M F u A f hF n, standard_cut ν z d M A _ hM n]

end StressTensor.Local.RotatedWindow
end
