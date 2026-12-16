module

public import UniqueCFT.Entropy.Loop.ForceReflection
public import UniqueCFT.Entropy.Loop.ForceHalfDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two standard planar corners and their straight-edge pressures. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Real Set TwoSided

def sharp (β : ℝ) : Set ℂ := {z | z.im < 0 ∧ sin β*z.re > cos β*z.im}

def elbow (β : ℝ) : Set ℂ := {z | 0 < z.re ∧ sin β*z.re > cos β*z.im}

def O (S : Finset Site → ℝ) (β x : ℝ) := pressure S (sharp β) (x : ℂ)

open scoped ComplexConjugate
variable {S : Finset Site → ℝ}

theorem sharp_mirror (β : ℝ) (z : ℂ) : mirror 0 β z ∈ sharp β ↔ z ∈ sharp β := by
  simp only [sharp,mem_ofPred_eq,mirror_re,mirror_im,add_zero,sub_zero]
  have h := congrArg (fun t : ℝ => t*z.im) (sin_sq_add_cos_sq β)
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂,h]

theorem sharp_slant (hf : Inner.FlipInvariant S) (β x : ℝ) :
    pressure S (sharp β) (Complex.mk (-(cos β)*x) (-(sin β)*x)) = O S β x := by
  let D := (fun w => rotation (-Circle.exp β) w + mirrorShift 0 β) ⁻¹' sharp β
  have h := (pressure_motion (A := D) (B := sharp β) S (-Circle.exp β)
    (mirrorShift 0 β) (fun _ => Iff.rfl) (conj (x : ℂ))).trans
      (pressure_reflect hf (sharp_mirror β) (x : ℂ))
  have hz : mirror 0 β (x : ℂ) = Complex.mk (-(cos β)*x) (-(sin β)*x) := by
    apply Complex.ext
    · simp [mirror_re]
    · simp [mirror_im]
  rw [← hz]
  exact h

theorem elbow_rotate (β : ℝ) (z : ℂ) :
    rotation (Circle.exp β) z ∈ elbow β ↔ z ∈ sharp (π/2-β) := by
  simp only [elbow,sharp,mem_ofPred_eq,rotation_apply,Circle.coe_exp,Complex.mul_re,
    Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    sin_pi_div_two_sub,cos_pi_div_two_sub]
  have h := congrArg (fun t : ℝ => t*z.im) (sin_sq_add_cos_sq β)
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂,h]

theorem elbow_pressure (S : Finset Site → ℝ) (β : ℝ) (z : ℂ) :
    pressure S (elbow β) (rotation (Circle.exp β) z) = pressure S (sharp (π/2-β)) z := by
  simpa only [add_zero] using pressure_motion (A := sharp (π/2-β)) (B := elbow β) S
    (Circle.exp β) 0 (fun w => by rw [add_zero,elbow_rotate]) z

theorem elbow_top (S : Finset Site → ℝ) (β x : ℝ) :
    pressure S (elbow β) (Complex.mk (x*cos β) (x*sin β)) = O S (π/2-β) x := by
  have he : rotation (Circle.exp β) (x : ℂ) = Complex.mk (x*cos β) (x*sin β) := by
    apply Complex.ext <;> simp only [rotation_apply,Circle.coe_exp,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  rw [← he,elbow_pressure]
  rfl

theorem elbow_bottom (hf : Inner.FlipInvariant S) (β x : ℝ) :
    pressure S (elbow β) (Complex.mk 0 (-x)) = O S (π/2-β) x := by
  rw [← sharp_slant hf,← elbow_pressure]
  congr 1
  apply Complex.ext <;>
    simp only [rotation_apply,Circle.coe_exp,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sin_pi_div_two_sub,cos_pi_div_two_sub]
  · ring
  · linarith only [congrArg (fun t : ℝ => t*x) (sin_sq_add_cos_sq β)]

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
