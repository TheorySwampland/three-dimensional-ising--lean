module

public import UniqueCFT.Entropy.Repair.Warp.Trace
public import UniqueCFT.Entropy.Repair.Warp.Side
public import UniqueCFT.Entropy.Repair.BentWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sampled order has no ties at the points used in the test.
Only Euclidean rotations enter the orientation average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Real Metric Filter MeasureTheory Sweep Sweep.Anchor Geometry.RepairArc

variable {g : Bend} {r R s x β b ρ a N γ : ℝ} {z : ℂ}

theorem center_avoid (h : ‖center s γ N z‖ < r) :
    ∀ᵐ u ∂orientation, ∀ i : Site, i ≠ 0 →
      edge r (center s γ N (z + rotation u (embed i))) ≠ 0 := by
  let y := N • (⟨-(s*sin γ),-(s*(1-cos γ))⟩ : ℂ)
  let c := rotation (Circle.exp (- -γ)) |>.symm <| (pole r-y)
  have hc : center s γ N c = pole r := by
    change rotation (Circle.exp (- -γ)) c + y = _
    rw [show rotation (Circle.exp (- -γ)) c = pole r-y from
      (rotation (Circle.exp (- -γ))).apply_symm_apply _,sub_add_cancel]
  have he : z ≠ c := by
    intro he
    rw [he,hc] at h
    have hr : 0 ≤ r := (norm_nonneg _).trans h.le
    have hh : |(pole r).im| = r := by simp [pole,abs_of_nonneg hr]
    exact h.not_ge (hh.symm.trans_le (Complex.abs_im_le_norm _))
  filter_upwards [ae_avoid_circle (r := r) he] with u hu i hi
  rw [edge_dist,sub_ne_zero]
  change dist (center s γ N _) (pole r) ^ 2 ≠ _
  rw [←hc,center_dist]
  exact mt (sq_eq_sq₀ dist_nonneg ((norm_nonneg _).trans h.le)).mp (hu i hi)

namespace Section

variable (h : Section g r R s x β b ρ a)
include h

theorem clear (hn : 0 < N) (hz : z ∈ g.active) :
    ∀ᵐ u ∂orientation, ∀ i : Site, i ≠ 0 →
      Clear (N*s) (N*x) (center s (theta r g.α) N (N • bend z + rotation u (embed i))) := by
  have hm := h.new_bound (Or.inl (g.active_box hz))
  have he : ‖center s (theta r g.α) N (N • bend z)‖ < N*s := by
    rw [center_scale,norm_smul,Real.norm_of_nonneg hn.le]
    exact mul_lt_mul_of_pos_left (by
      linarith only [hm,h.control.angle_small,h.range.1]) hn
  have he' := he.trans (mul_lt_mul_of_pos_left
    (by linarith only [h.inner,h.s_pos] : s < x) hn)
  filter_upwards [center_avoid he,center_avoid he'] with u hu hv i hi
  exact ⟨hu i hi,hv i hi⟩

theorem untied (hn : 0 < N) (hz : z ∈ g.active) (he : g.clock z = r) :
    Untied (magnify N (active g)) (time g N) (N • bend z) := by
  filter_upwards [h.clear hn hz] with u hu i hi hm
  have hh := hu i hi
  obtain ⟨_,⟨w,hw,rfl⟩,hx⟩ := hm
  rw [← hx,center_scale] at hh
  rw [← hx,time_at g hn (old_active_height hw.1),time_at g hn (old_active_height hz),he]
  exact h.no_tie hw.1 hh.scale

end Section
end UniqueCFT.Entropy.Repair.Warp
end
