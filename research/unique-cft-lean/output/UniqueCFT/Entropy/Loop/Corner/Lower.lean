module

public import UniqueCFT.Entropy.Inner.Radial.Symmetry
public import UniqueCFT.Entropy.Loop.Corner.Half
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unsymmetrized root increment on both edges of the corner.
All congruences are exact before passing to a limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real Inner.Polygon
open scoped ComplexConjugate

variable {S : Finset Site → ℝ}

def Lo (S : Finset Site → ℝ) (β x : ℝ) := rootCost S (sharp β) (x : ℂ)

theorem measurable_Lo (S : Finset Site → ℝ) (β : ℝ) : Measurable (Lo S β) :=
  measurable_rootCost S (K := fun _ : ℝ => sharp β)
    (measurable_snd (measurable_sharp β)) Complex.measurable_ofReal

theorem Lo_slant (hf : Inner.FlipInvariant S) (β x : ℝ) :
    rootCost S (sharp β) (Complex.mk (-(cos β)*x) (-(sin β)*x)) = Lo S β x := by
  have hu : mirrorShift 0 β = 0 := by apply Complex.ext <;> simp [mirrorShift]
  have hv (z : ℂ) : mirror 0 β z = ((-Circle.exp β : Circle) : ℂ) * conj z := by
    rw [mirror,hu,add_zero,rotation_apply]
  have he : mirror 0 β (x : ℂ) = Complex.mk (-(cos β)*x) (-(sin β)*x) := by
    apply Complex.ext <;> simp [mirror_re,mirror_im]
  rw [← he,hv]
  exact rootCost_reflect hf (-Circle.exp β) (fun w => by rw [← hv,sharp_mirror]) _

theorem Lo_rotate (S : Finset Site → ℝ) (β : ℝ) (z : ℂ) :
    rootCost S (elbow β) (rotation (Circle.exp β) z) = rootCost S (sharp (π/2-β)) z := by
  simpa only [add_zero] using rootCost_motion (A := sharp (π/2-β)) (B := elbow β) S
    (Circle.exp β) 0 (fun w => by rw [add_zero,elbow_rotate]) z

theorem Lo_top (S : Finset Site → ℝ) (β x : ℝ) :
    rootCost S (elbow β) (Complex.mk (x*cos β) (x*sin β)) = Lo S (π/2-β) x := by
  have he : rotation (Circle.exp β) (x : ℂ) = Complex.mk (x*cos β) (x*sin β) := by
    apply Complex.ext <;> simp only [rotation_apply,Circle.coe_exp,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  rw [← he,Lo_rotate]
  rfl

theorem Lo_bottom (hf : Inner.FlipInvariant S) (β x : ℝ) :
    rootCost S (elbow β) (Complex.mk 0 (-x)) = Lo S (π/2-β) x := by
  rw [← Lo_slant hf,← Lo_rotate]
  congr 1
  apply Complex.ext <;>
    simp only [rotation_apply,Circle.coe_exp,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sin_pi_div_two_sub,cos_pi_div_two_sub]
  · ring
  · linarith only [congrArg (fun t : ℝ => t*x) (sin_sq_add_cos_sq β)]

theorem mem_right_angle (z : ℂ) :
    z ∈ sharp (π/2) ↔ z.im < 0 ∧ 0 < z.re := by simp [sharp]

theorem Lo_vertical (hf : Inner.FlipInvariant S) (x : ℝ) :
    rootCost S (sharp (π/2)) (Complex.mk 0 (-x)) = Lo S (π/2) x := by
  simpa using Lo_slant hf (π/2) x

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
