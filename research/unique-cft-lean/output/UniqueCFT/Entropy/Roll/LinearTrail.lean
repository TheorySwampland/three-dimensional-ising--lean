module

public import UniqueCFT.Entropy.Roll.LinearPhysical
public import UniqueCFT.Geometry.Roll.LinearRear
public import UniqueCFT.Geometry.Roll.ForwardGap
import Mathlib.Tactic.Linarith

/-! Normalize the moving rear at the original disk. For an observed
point outside the current disk, a radial displacement of at most twice
the elapsed time reaches the exterior of the initial disk and stays
inside the full-size witness disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set Metric Real Geometry.Roll ArcLoop

variable {x κ d ψ s δ : ℝ} {z p : ℂ}

def extendedRear (x d ψ : ℝ) := closedBall (0:ℂ) 1 ∪ g x '' rear d ψ

theorem extend_window (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) (ψ : ℝ) :
    Window (g x '' rear d ψ) :=
  ⟨(image_rear_open hd hx ψ).measurableSet,isBounded_closedBall.subset (image_rear_bound hd hx ψ)⟩

theorem extended_window (hd : d ∈ Icc (3/2) 3) (hx : |x| ≤ 1/32) (ψ : ℝ) :
    Window (extendedRear x d ψ) :=
  (window_closedBall _ _).union (extend_window hd hx ψ)

theorem radial_push (hk : κ ∈ Ioo 0 1) (hs : 0 < s)
    (hz : dist z p < 1-κ*s) (hn : 1-κ*s ≤ ‖z‖) :
    ∃ v : ℂ, 1 < ‖v‖ ∧ dist v p < 1 ∧ dist (z+(s:ℂ)) v ≤ 3*s := by
  let u := min (2*s) ((1-dist z p+κ*s)/2)
  have hl : κ*s < u := lt_min (by linarith only [mul_lt_mul_of_pos_right hk.2 hs,hs])
    (by linarith only [hz])
  have hu := (mul_pos hk.1 hs).trans hl
  have ha : u ≤ 2*s := min_le_left _ _
  have hb : u ≤ (1-dist z p+κ*s)/2 := min_le_right _ _
  let v := z + (u:ℂ)*direction z
  have he : ‖v‖ = ‖z‖+u := by
    have hv : v = ((‖z‖+u:ℝ):ℂ)*direction z := by
      rw [Complex.ofReal_add,add_mul,norm_mul_direction]
    rw [hv,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hu.le)]
  have hq : dist v z = u := by
    rw [dist_eq_norm,show v-z = (u:ℂ)*direction z by unfold v; rw [add_sub_cancel_left],
      norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg hu.le]
  refine ⟨v,by linarith only [he,hl,hn],(dist_triangle v z p).trans_lt ?_,
    (dist_triangle (z+(s:ℂ)) z v).trans ?_⟩
  · linarith only [hq,hb,hz]
  rw [dist_comm z v,hq,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  linarith only [ha]

theorem trail_unit (hc : RearCover x δ) (hd : d ∈ Icc (3/2) 3)
    (hp : ψ ∈ Icc (3*π/8) (π/2)) (hk : κ ∈ Ioo 0 1) (hs : 0 < s)
    (hu : 3*s ≤ δ) (hz : z ∈ trail true d (1-κ*s) ψ) :
    z+(s:ℂ) ∈ Geometry.Roll.Linear.swept 1 κ s ∪ extendedRear x d ψ := by
  by_cases ht : ‖z‖ < 1-κ*s
  · left
    exact Geometry.Roll.Linear.current_disk hs.le
      (by rwa [mem_ball,dist_eq_norm,add_sub_cancel_right])
  right
  by_cases hb : ‖z+(s:ℂ)‖ ≤ 1
  · exact Or.inl (mem_closedBall_zero_iff.mpr hb)
  obtain ⟨θ,hθ,hh⟩ := hz
  change dist z (center d θ) < 1-κ*s at hh
  obtain ⟨v,hv,hv',hv''⟩ := radial_push hk hs hh (le_of_not_gt ht)
  exact Or.inr (hc d hd ψ hp v ⟨⟨θ,hθ,hv'⟩,fun h => hv.not_ge
    (mem_closedBall_zero_iff.mp h)⟩ _ (hv''.trans hu) (lt_of_not_ge hb))

end UniqueCFT.Entropy.Sweep.Roll
end
