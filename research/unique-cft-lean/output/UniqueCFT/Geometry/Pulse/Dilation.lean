module

public import UniqueCFT.Geometry.Pulse.Develop
import Mathlib.Tactic.Ring

/-! Dilation commutes with causal development. The preimage formula
holds without any restriction on the dilation coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

theorem position_smul (r : ℝ) (p : Point) : position (r • p) = r • position p := by
  apply Complex.ext <;> simp [position]
  ring

theorem time_smul (r : ℝ) (p : Point) : time (r • p) = r * time p := by
  simp [time]
  ring

theorem develop_preimage_smul (r : ℝ) (A : Set ℂ) :
    develop ((fun z => r • z) ⁻¹' A) = (fun p => r • p) ⁻¹' develop A := by
  ext p
  simp only [mem_develop,mem_preimage,position_smul,time_smul,smul_add,smul_smul]

theorem develop_image_preimage {r : ℝ} (hr : r ≠ 0) (A : Set ℂ) :
    (fun p : Point => r • p) '' develop ((fun z => r • z) ⁻¹' A) = develop A := by
  rw [develop_preimage_smul]
  exact image_preimage_eq _ (fun p => ⟨r⁻¹ • p,smul_inv_smul₀ hr p⟩)

end UniqueCFT.Geometry.Pulse
end
