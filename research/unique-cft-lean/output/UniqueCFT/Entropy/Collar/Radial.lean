module

public import UniqueCFT.Geometry.Collar.Station
public import UniqueCFT.Entropy.Curve.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both radial cuts are placed in oriented straight frames. Their
real coordinates therefore point from the large wing to the small
wing, including at the lower contact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy Entropy.Sweep Set Metric

variable {s r t η u ρ δ : ℝ} {z : ℂ} {j : Bool}

def faces (j : Bool) (z : ℂ) : Prop := if j then 0 ≤ z.im else z.im ≤ 0

theorem choose_face (z : ℂ) : ∃ j, faces j z := by
  rcases le_total 0 z.im with h|h
  · exact ⟨true,h⟩
  exact ⟨false,h⟩

namespace Sector
variable (g : Sector t u)

def axis (j : Bool) : Circle := ⟨⟨u,if j then t else -t⟩,by
  change Complex.mk u (if j then t else -t) ∈ sphere (0:ℂ) 1
  rw [mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  cases j <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith only [g.unit]⟩

def go (r ρ : ℝ) (j : Bool) :=
  Curve.frame (g.axis j) (rotation (g.axis j) (anchor r t u ρ j))

theorem go_norm (r ρ : ℝ) (j : Bool) (z : ℂ) :
    ‖g.go r ρ j z‖ = dist z (anchor r t u ρ j) := by
  rw [go,Curve.frame,← map_sub,LinearIsometryEquiv.norm_map,dist_eq_norm]

theorem go_disk (r ρ : ℝ) (j : Bool) :
    g.go r ρ j ⁻¹' ball 0 ρ = pad r t u ρ j := by
  ext z
  rw [mem_preimage,mem_ball,dist_zero_right,g.go_norm]
  rfl

theorem go_re (r ρ : ℝ) (hz : faces j z) :
    (g.go r ρ j z).re = -across t u z := by
  rw [go,Curve.frame,← map_sub,rotation_apply,Complex.mul_re,Complex.sub_re,Complex.sub_im]
  cases j
  · simp only [axis,anchor,station,across,Bool.false_eq_true,↓reduceIte,
      abs_of_nonpos (show z.im ≤ 0 from hz)]
    ring
  simp only [axis,anchor,station,across,↓reduceIte,abs_of_nonneg (show 0 ≤ z.im from hz)]
  ring

theorem go_im (r ρ : ℝ) (hz : faces j z) :
    |(g.go r ρ j z).im| = |along t u z - (r-ρ)| := by
  rw [go,Curve.frame,← map_sub,rotation_apply,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  cases j
  · rw [← abs_neg (along t u z - (r-ρ))]
    congr 1
    simp only [axis,anchor,station,along,Bool.false_eq_true,↓reduceIte,
      abs_of_nonpos (show z.im ≤ 0 from hz)]
    linear_combination (r-ρ)*g.unit
  congr 1
  simp only [axis,anchor,station,along,↓reduceIte,abs_of_nonneg (show 0 ≤ z.im from hz)]
  linear_combination -(r-ρ)*g.unit

include g in
theorem in_pad (r ρ : ℝ) (hf : faces j z) (hx : across t u z = 0)
    (hy : |along t u z - (r-ρ)| < ρ) : z ∈ pad r t u ρ j := by
  change dist z (anchor r t u ρ j) < ρ
  rw [← g.go_norm]
  rw [← g.go_im r ρ hf] at hy
  have he := g.go_re r ρ hf
  rw [hx,neg_zero] at he
  have hp := (abs_nonneg _).trans_lt hy
  rw [← sq_lt_sq₀ (norm_nonneg _) hp.le,Complex.sq_norm,Complex.normSq_apply,he,
    zero_mul,zero_add,← pow_two,← sq_abs]
  exact pow_lt_pow_left₀ hy (abs_nonneg _) (by decide)

end Sector
end UniqueCFT.Geometry.Collar.Band
end
