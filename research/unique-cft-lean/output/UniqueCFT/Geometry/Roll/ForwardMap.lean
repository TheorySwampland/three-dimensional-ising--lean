module

public import UniqueCFT.Geometry.Roll.ForwardImage
public import UniqueCFT.Geometry.Roll.ForwardSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two opposite choices of the rear window are related by a single
disk automorphism. All denominators stay away from zero even on the
closures of the relevant windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric Filter
open scoped Topology

variable {x κ d ψ h : ℝ} {z : ℂ} {U : Set ℂ}

def rewind (x : ℝ) : ℝ := -2*x/(1+x^2)

theorem rewind_bound (hx : 0 ≤ x) : |rewind x| ≤ 2*x := by
  rw [rewind,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg hx,abs_of_pos (by positivity : 0 < 1+x^2)]
  exact div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

theorem g_open_window (hx : |x| < 1) (h : IsOpen U)
    (hd : ∀ z ∈ U, 1+(x:ℂ)*z ≠ 0) : IsOpen (g x '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have hp := g_inv_den hx (hd _ hz)
  have hc := (g_continuousAt hp).tendsto
  rw [g_inv hx (hd _ hz)] at hc
  have he := (show Continuous (fun w : ℂ => 1 + ((-x:ℝ):ℂ)*w) by fun_prop).continuousAt
    (x := g x z)
  filter_upwards [hc.eventually (h.eventually_mem hz),he.eventually_ne hp] with w hw hw'
  exact ⟨_,hw,by simpa only [neg_neg] using g_inv (x := -x) (by rwa [abs_neg]) hw'⟩

theorem g_disk (hx : |x| < 1) : g x '' ball 0 1 = ball 0 1 := by
  have hm {x : ℝ} (hh : |x| < 1) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 1+(x:ℂ)*z ≠ 0 :=
    g_den ((mul_le_of_le_one_right (abs_nonneg x) (mem_ball_zero_iff.mp hz).le).trans_lt hh)
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact mem_ball_zero_iff.mpr ((g_mem hx (hm hx hz)).mpr (mem_ball_zero_iff.mp hz))
  intro z hz
  have h' : |-x| < 1 := by rwa [abs_neg]
  exact ⟨_,mem_ball_zero_iff.mpr ((g_mem h' (hm h' hz)).mpr (mem_ball_zero_iff.mp hz)),
    by simpa only [neg_neg] using g_inv h' (hm h' hz)⟩

theorem disk_param (hκ : κ ≤ 1) (hx : x ∈ Ioc 0 (κ/2048)) : x ∈ Ioo 0 (1/8) :=
  ⟨hx.1,by linarith only [hx.2,hκ]⟩

theorem image_rear_den (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32)
    (hz : z ∈ closure (rear d ψ)) : 1+(x:ℂ)*z ≠ 0 :=
  g_den ((mul_le_mul hx (rear_bound hd hz) (norm_nonneg _) (by norm_num)).trans_lt (by norm_num))

theorem image_rear_open (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) (ψ : ℝ) :
    IsOpen (g x '' rear d ψ) :=
  g_open_window (by linarith only [hx]) (open_rear _ _)
    (fun _ hz => image_rear_den hd hx (subset_closure hz))

theorem image_rear_bound (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) (ψ : ℝ) :
    g x '' rear d ψ ⊆ closedBall 0 16 := by
  rintro _ ⟨z,hz,rfl⟩
  have hz' := rear_bound hd (subset_closure hz)
  have hl : 1/2 ≤ ‖1+(x:ℂ)*z‖ := by
    have hh := norm_sub_le (1+(x:ℂ)*z) ((x:ℂ)*z)
    rw [add_sub_cancel_right,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hh
    linarith only [hh,mul_le_mul hx hz' (norm_nonneg _) (by norm_num)]
  rw [mem_closedBall_zero_iff,g,norm_div,div_le_iff₀
    ((by norm_num : (0:ℝ)<1/2).trans_le hl)]
  have hu := norm_add_le z (x:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hu
  linarith only [hl,hx,hz',hu]

theorem rewind_den (hκ : κ ≤ 1) (hx : x ∈ Ioc 0 (κ/2048))
    (hz : z ∈ closedBall (0:ℂ) 16) : 1+(rewind x:ℂ)*z ≠ 0 := by
  refine g_den ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
    (abs_nonneg _)).trans_lt ?_)
  linarith only [hκ,hx.2,rewind_bound hx.1.le]

private theorem composition {z : ℂ}
    (h₁ : 1+(x:ℂ)*z ≠ 0) (h₂ : 1+((-x:ℝ):ℂ)*z ≠ 0)
    (h₃ : 1+(rewind x:ℂ)*g x z ≠ 0) :
    g (rewind x) (g x z) = g (-x) z := by
  have ha : 1+(x:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : 1+x^2 ≠ 0)
  apply mul_right_cancel₀ h₃
  rw [g_mul h₃]
  apply mul_right_cancel₀ h₂
  rw [mul_right_comm (g (-x) z),g_mul h₂]
  simp only [rewind,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_ofNat]
  field_simp
  linear_combination (norm := ring) (1-(x:ℂ)^2) * g_mul h₁

theorem rewind_rear (hd : d ∈ Icc (3/2) 3) (hκ : κ ≤ 1)
    (hx : x ∈ Ioc 0 (κ/2048)) (ψ : ℝ) :
    g (rewind x) '' (g x '' rear d ψ) = g (-x) '' rear d ψ := by
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ]
  rw [image_image]
  refine image_congr fun z hz => ?_
  exact composition (image_rear_den hd hx' (subset_closure hz))
    (rear_den hd (disk_param hκ hx) (subset_closure hz))
    (rewind_den hκ hx (image_rear_bound hd hx' ψ (mem_image_of_mem _ hz)))

end UniqueCFT.Geometry.Roll
end
