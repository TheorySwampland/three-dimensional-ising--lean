module

public import UniqueCFT.Conformal.Cap.Fit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The un-tilted inverse radius is precisely the vertical double
cone. In one direction test the null ray opposite the spatial point.
In the other direction a positive definite upper-tip quadratic form
bounds the price at every finite angular parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open UniqueCFT.Geometry Geometry.Sector Geometry.RayCut Diamond Diamond.Future
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski GNS.Spectrum Set

variable {t : ℝ} {x : Point 2}

private theorem upper_light (hx : x ∈ region 0 t) (y : ℝ) :
    light 1 (-y) (nullFrame x) < t * (1+y^2) := by
  have ha := first_lt hx.2
  have hb := hx.2.2
  simp [time] at ha
  simp only [square_eq,Fin.sum_univ_two] at hb
  rw [zero_add] at hb
  change -(t*1 - x 0)^2 + ((t*0 - x 1)^2 + (t*0 - x 2)^2) < 0 at hb
  have hn : 0 < t - x 0 - x 1 := by linarith [(abs_lt.mp ha).2]
  apply lt_of_mul_lt_mul_left _ hn.le
  change (t - x 0 - x 1) * (1^2 * (0 - (x 1 - x 0)) - 2*1*(-y)*x 2 + (-y)^2*(x 1+x 0)) < _
  linarith only [hb,sq_nonneg ((t-x 0-x 1)*y-x 2)]

private theorem vertical_mem (ht : 0 < t) (hx : x ∈ region 0 t) (y : ℝ) :
    Cone.vertical t y ≤ price (nullFrame x) y := by
  have hc := vertical_subset_constant ht (mem_image_of_mem nullFrame hx)
  have hd := cone_depth hc
  have hh := cone_height hc
  rw [Cone.vertical, div_le_iff₀ ht]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+y^2)
  have he := light_bound hd hh 1 (-y) y
  have hl := mul_le_mul_of_nonneg_right (upper_light hx y).le (price_pos hd hh y).le
  refine (le_of_eq ?_).trans ((he.trans hl).trans_eq ?_) <;> ring

private theorem lower_tip (hd : 0 < depth 0 (nullFrame x))
    (hh : 0 < height 0 (nullFrame x)) : x ∈ openFutureCone 2 := by
  have he := determinant_pos hd hh
  have hv := lt_of_le_of_lt (div_nonneg (sq_nonneg _) hd.le) (sub_pos.mp hh)
  change 0 < 0 - (x 1 - x 0) at hd
  change 0 < x 1 + x 0 at hv
  change 0 < (0 - (x 1 - x 0)) * (x 1+x 0) - x 2 ^ 2 at he
  simp only [openFutureCone,Set.mem_ofPred_eq,square_eq,Fin.sum_univ_two]
  change 0 < x 0 ∧ -(x 0)^2 + ((x 1)^2+(x 2)^2) < 0
  constructor <;> linarith only [he,hd,hv]

private theorem upper_tip (h : ∀ θ : ℝ, projection θ (nullFrame x) < t) :
    t • time - x ∈ openFutureCone 2 := by
  let z : ℂ := ⟨-x 1,-x 2⟩
  have he : projection z.arg (nullFrame x) = x 0 + ‖z‖ := by
    rw [projection_frame]
    have hc : ‖z‖ * Real.cos z.arg = -x 1 := Complex.norm_mul_cos_arg z
    have hs : ‖z‖ * Real.sin z.arg = -x 2 := Complex.norm_mul_sin_arg z
    linear_combination -(Real.cos z.arg) * hc - Real.sin z.arg * hs +
      ‖z‖ * Real.sin_sq_add_cos_sq z.arg
  have hd : ‖z‖ < t - x 0 := by linarith only [h z.arg,he]
  have hp : 0 < t - x 0 := (norm_nonneg _).trans_lt hd
  have hq := pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm,Complex.normSq_apply] at hq
  change -x 1 * -x 1 + -x 2 * -x 2 < _ at hq
  simp only [openFutureCone,Set.mem_ofPred_eq,square_eq,Fin.sum_univ_two]
  change 0 < t*1 - x 0 ∧ -(t*1 - x 0)^2 + ((t*0 - x 1)^2 + (t*0 - x 2)^2) < 0
  constructor <;> linarith only [hp,hq]

theorem vertical_region (ht : 0 < t) :
    cone (Cone.vertical t) = nullFrame '' region 0 t := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨x,rfl⟩ := nullFrame.surjective p
    refine ⟨x,⟨?_,?_⟩,rfl⟩
    · rw [zero_smul,sub_zero]
      exact lower_tip (cone_depth hp) (cone_height hp)
    · rw [zero_add]
      apply upper_tip
      intro θ
      have hm := tilted_mono ht θ (zero_le_one : (0:ℝ) ≤ 1)
      change Cone.tilted 0 t θ ≤ Cone.tilted 1 t θ at hm
      rw [tilted_one] at hm
      have hc := cone_anti hm hp
      rw [tilted_zero ht] at hc
      exact hc.2.2
  · apply interior_maximal _ (nullFrame.isOpenMap _ (isOpen_region 0 t))
    rintro _ ⟨x,hx,rfl⟩
    have hc := vertical_subset_constant ht (mem_image_of_mem nullFrame hx)
    exact ⟨cone_depth hc,cone_height hc,vertical_mem ht hx⟩

end UniqueCFT.Cap
end
