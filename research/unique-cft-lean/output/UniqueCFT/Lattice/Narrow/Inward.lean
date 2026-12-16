module

public import UniqueCFT.Lattice.Narrow.Projection
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local interior cone makes small variable distance levels graphs.
The cone supplies a translated ball at a nearest boundary point. Its
separation from the other test ball controls a chord, uniformly even
when the distance level tends to zero at the edge of a patch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open Set Metric

structure InwardCone (U : Set ℂ) (q : ℂ) (r κ : ℝ) (e : ℂ) : Prop where
  radius : 0 < r
  width : 0 < κ
  unit : ‖e‖ = 1
  slide : ∀ p ∈ closure U ∩ ball q (4*r), ∀ a ∈ Ioo (0:ℝ) (2*r),
    ball (p + a • e) (κ*a) ⊆ closure U

namespace InwardCone

variable {U A : Set ℂ} {q e z w : ℂ} {κ r : ℝ}

def axis (e z : ℂ) := e⁻¹ * z

theorem axis_dist (he : ‖e‖ = 1) (w z : ℂ) :
    dist w z = ‖axis e w - axis e z‖ := by
  rw [axis,axis,← mul_sub,norm_mul,norm_inv,he,inv_one,one_mul,dist_eq_norm]

theorem across (he : ‖e‖ = 1) (w z : ℂ) :
    dist w (z + ((axis e w).re - (axis e z).re) • e) =
      |(axis e w).im - (axis e z).im| := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have ha (t : ℝ) : axis e (z + t • e) = axis e z + (t:ℂ) := by
    rw [axis,axis,Complex.real_smul,mul_add,mul_left_comm,inv_mul_cancel₀ hn,mul_one]
  rw [axis_dist he,ha]
  have hs : axis e w - (axis e z + (((axis e w).re - (axis e z).re : ℝ):ℂ)) =
      (((axis e w).im - (axis e z).im : ℝ):ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hs,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem slope (h : InwardCone U q r κ e) (hn : U.Nonempty)
    (hz : z ∈ ball q r) (hw : w ∈ ball q r)
    (hd : infDist z U ≤ r) (hp : 0 < infDist w U)
    (hl : infDist z U - infDist w U ≤ κ/2 * dist w z)
    (he : (axis e z).re ≤ (axis e w).re) :
    dist w z ≤ (2*(1+κ)/κ) * |(axis e w).im - (axis e z).im| := by
  let a := (axis e w).re - (axis e z).re
  let b := |(axis e w).im - (axis e z).im|
  have ha : 0 ≤ a := sub_nonneg.mpr he
  have hu : a ≤ dist w z := by
    rw [axis_dist h.unit]
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re]
    exact le_abs_self _
  have hv : dist w z ≤ a+b := by
    rw [axis_dist h.unit]
    have hh := Complex.norm_le_abs_re_add_abs_im (axis e w-axis e z)
    rw [Complex.sub_re,Complex.sub_im,abs_of_nonneg ha] at hh
    exact hh
  have hs : κ*a ≤ b + κ/2 * dist w z := by
    rcases ha.eq_or_lt with h₀|h₀
    · rw [←h₀,mul_zero]
      exact add_nonneg (abs_nonneg _) (mul_nonneg (half_pos h.width).le dist_nonneg)
    obtain ⟨p,hu',hzp⟩ := exists_mem_closure_infDist_eq_dist hn z
    rw [mem_ball] at hz hw
    have hx : a < 2*r := by linarith only [hu,dist_triangle_right w z q,hw,hz]
    have hc : p ∈ ball q (4*r) := by
      rw [mem_ball]
      linarith only [dist_triangle_left p q z,hd,hzp,hz,h.radius]
    have hi := h.slide p ⟨hu',hc⟩ a ⟨h₀,hx⟩
    have hh : Disjoint (ball w (infDist w U)) (ball (p+a • e) (κ*a)) := by
      rw [← infDist_closure]
      exact disjoint_ball_infDist.mono_right hi
    have hy := (disjoint_ball_ball_iff hp (mul_pos h.width h₀)).mp hh
    have ht := dist_triangle w (z+a • e) (p+a • e)
    rw [dist_add_right] at ht
    have ha' : dist w (z+a • e) = b := across h.unit _ _
    linarith only [hy,ht,hzp,ha',hl]
  rw [div_mul_eq_mul_div,le_div_iff₀ h.width]
  linarith only [hs,mul_le_mul_of_nonneg_left hv h.width.le]

theorem of_open (hr : 0 < r) (hk : 0 < κ) (he : ‖e‖ = 1)
    (hi : ∀ p ∈ U ∩ ball q (4*r), ∀ a ∈ Ioo (0:ℝ) (2*r),
      ball (p + a • e) (κ*a) ⊆ U) : InwardCone U q r κ e := by
  refine ⟨hr,hk,he,?_⟩
  rintro p ⟨hp,hq⟩ a ha w hw
  let S := ball q (4*r) ∩ (fun z => z + a • e) ⁻¹' (ball w (κ*a))
  have ho : IsOpen S := isOpen_ball.inter (isOpen_ball.preimage (continuous_id.add continuous_const))
  have hm : p ∈ S := ⟨hq,mem_ball'.mpr (mem_ball.mp hw)⟩
  obtain ⟨z,hz,hu⟩ := (_root_.mem_closure_iff.mp hp) S ho hm
  exact subset_closure (hi z ⟨hu,hz.1⟩ _ ha (mem_ball'.mpr (mem_ball.mp hz.2)))

theorem cover (h : InwardCone U q r κ e) (hn : U.Nonempty)
    (ha : A ⊆ ball q r) (hd : ∀ z ∈ A, infDist z U ∈ Ioc 0 r)
    (hl : ∀ z ∈ A, ∀ w ∈ A, infDist z U - infDist w U ≤ κ/2 * dist w z) :
    CurveCover A := by
  let k := 2*(1+κ)/κ
  have hk : 0 < k := by unfold k; have := h.width; positivity
  have hc : Continuous (fun z : ℂ => k * (axis e z).im) := by unfold axis; fun_prop
  apply CurveCover.of_projection (isBounded_ball.subset ha) hc
  intro z hz w hw
  rw [←mul_sub,abs_mul,abs_of_pos hk]
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg hk.le (abs_nonneg _)) (by norm_num))
  rcases le_total (axis e w).re (axis e z).re with he|he
  · exact h.slope hn (ha hw) (ha hz) (hd w hw).2 (hd z hz).1 (hl w hw z hz) he
  rw [dist_comm,abs_sub_comm]
  exact h.slope hn (ha hz) (ha hw) (hd z hz).2 (hd w hw).1 (hl z hz w hw) he

end InwardCone
end UniqueCFT.Narrow
end
