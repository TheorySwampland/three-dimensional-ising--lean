module

public import StressTensor.Local.RotatedWindow.Cut
public import StressTensor.Local.Rotated.Main

/-! Fixed positive relative width and integer cutoff for the complete commensurable frame. -/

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

/-- At fixed positive width ratio the entire rotated window has the same
limit as the unrotated window with the reflected exterior field. -/
theorem cosine (h : IsMagneticCFTLimit ν z μ W Δ)
    (d : Stage) (M : ℕ) (hM : d.M = (M:ℝ)) (F : ∀ n, Frame (d.s n)) (u : Point 2)
    (hF : ∀ n, (F n).U = householder u) (A : Tensor) (f : UnitTest) :
    Tendsto (fun n => (F n).cut ν (transform (householder u) A) (Bump.φ 1) (d.R n)
        (d.sensor z false f.val n) M -
      Affine.cut ν (Bump.φ 1) A (d.sensor z false (reflected u f).val n)
        (d.R n) (d.s n) d.M) atTop (𝓝 0) := by
  refine cosine_of_matched ν z d M F u A f hM hF ?_
  intro y hy τ ht x x' hx hx'
  obtain ⟨L,hL,ho,ho'⟩ := paired_support hM u f hy
  rw [mirror_motion] at hx'
  exact Rotated.cosine_limit (x := x) (x' := x') (f := f.val) h u A (cutoff_pos hM) hL
    (d.grow.comp ht) (d.wide.comp ht) (d.ratio.comp ht) d.positive hx hx' ho ho'
    (fun n => F (τ n)) (fun n => hF (τ n))

end StressTensor.Local.RotatedWindow
end
