module

public import StressTensor.Primary.Basic
import StressTensor.Shear.Detect.Frame
import StressTensor.Primary.Span

/-! Two orthogonal pair differences relative to a common perpendicular
recover the difference for any two unit directions, including parallel ones. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {Δ c : ℝ} {K : MixedKernel} {k m : ℕ}

/-- Reflect the first vector to a coordinate axis to choose a common normal. -/
theorem common_perpendicular {e : Point 2} (he : radius e = 1) (f : Point 2) :
    ∃ v : Point 2, radius v = 1 ∧ e ⬝ᵥ v = 0 ∧ f ⬝ᵥ v = 0 := by
  let w := e - axis 0
  have hw : (mirror w).motion e = axis 0 :=
    mirror_compare (by rw [← UniqueCFT.radius_sq, ← UniqueCFT.radius_sq, he, radius_axis])
  obtain ⟨u,hu,hf,ha⟩ := Shear.Detect.common_axis (x := (mirror w).motion f)
  refine ⟨(mirror w).motion u, (mirror_radius _ _).trans hu, ?_, ?_⟩
  · rw [← mirror_dot w, mirror_twice, hw, ha]
  · rw [← mirror_dot w, mirror_twice, hf]

/-- The common pair cancels before passage to the limit and the common
dyad cancels by linearity of the first stress slot. -/
theorem tendsto_pair (hF : Primary.Fusion Δ K c)
    (x : Config 2 k) (y : Config 2 m) (p : Point 2)
    (hs : IsSeparated (Fin.cons p x) y) (A : Fin k → Tensor) (e f : Point 2)
    (he : radius e = 1) (hf : radius f = 1) :
    Tendsto (fun s : ℝ =>
      (Primary.pair Δ K x y A p e s - Primary.pair Δ K x y A p f s) / s ^ 3)
      (𝓝[>] 0) (𝓝 (c * Primary.head K x y A p (Primary.shear e f))) := by
  obtain ⟨v,hv,hev,hfv⟩ := common_perpendicular he f
  have h := (hF x y p hs A e v he hv hev).sub (hF x y p hs A f v hf hv hfv)
  rw [← mul_sub, ← Primary.head_sub, Primary.shear, Primary.shear, sub_sub_sub_cancel_right] at h
  simpa only [← sub_div, sub_sub_sub_cancel_right, Primary.shear] using h

end StressTensor.IsingIII.OPE
