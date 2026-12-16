module

public import UniqueCFT.Entropy.Repair.Join.Offset
public import UniqueCFT.Entropy.Loop.Splice.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The upper tangent ball is controlled by the opposite circle on
the positive half-plane and by the auxiliary contact ball elsewhere.
Only one side of the moving branch needs to be added to the reference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Set Real Metric Sweep.Anchor Sweep.Shoulder

variable {g : Bend} {β r : ℝ} {z : ℂ}

theorem window_norm (hg : g.Opening β) (hi : r ∈ g.interval) (hz : z ∈ g.zone) :
    ‖g.localAt r z‖ ≤ g.T/16 := by
  have hm := mul_le_mul_of_nonneg_left hg.small g.total.le
  have hl := mul_le_mul_of_nonneg_left (sin_le hg.positive.le) (g.positive hi).le
  have hr := mul_le_mul_of_nonneg_left (sin_le hg.positive.le) (g.positive (g.opposite hi)).le
  have ht : |(g.localAt r z).re| ≤ g.T*β := by
    rw [abs_le]
    constructor
    · linarith only [hg.left_limit hi hz,hl,mul_pos (g.positive (g.opposite hi)) hg.positive]
    linarith only [hg.right_limit hi hz,hr,mul_pos (g.positive hi) hg.positive]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (by linarith only [g.local_height hz hi,ht,hg.gap,hm,g.total])

theorem shifted_ball (hg : g.Opening β) (hi : r ∈ g.interval)
    (hz : g.rev z ∈ ball (pole (g.T/128)) (g.T/128)) :
    ‖g.localAt r z‖ ≤ g.T/16 ∧ dist (-g.localAt r z) (pole (g.T-r)) < g.T-r ∧
    ((g.localAt r z).re ≤ 0 → dist (-g.localAt r z) (pole (g.T/128)) < g.T/128) := by
  have hr := g.positive hi
  have hq := g.positive (g.opposite hi)
  have hp : 0 < g.T/128 := by linarith only [g.total]
  have he : RepairArc.chart (g.T-r) g.α (g.rev z) = -g.localAt r z := by
    rw [RepairArc.chart_eq]
    exact g.local_rev _ _
  have hv : ‖g.rev z‖ ≤ 2*(g.T/128) := by
    have hh := dist_triangle (g.rev z) (pole (g.T/128)) 0
    rw [dist_zero_right,dist_zero_right] at hh
    have hn : ‖pole (g.T/128)‖ = g.T/128 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hp.le,Complex.sq_norm,Complex.normSq_apply]
      simp [pole,sq]
    linarith only [hn,hh,mem_ball.mp hz]
  have ht : g.α ∈ Icc (0:ℝ) (1/32) := by
    rw [hg.angle]; constructor <;> linarith only [hg.positive,hg.small]
  refine ⟨?_,?_,?_⟩
  · have hh := RepairArc.shift_norm hq ht.1 (g.rev z)
    rw [he,norm_neg] at hh
    linarith only [hh,hv,mul_le_mul_of_nonneg_left ht.2 hq.le,g.total,hr]
  · rw [g.second_dist]
    exact pole_mono hp hz (by linarith only [hi.2,g.total])
  intro hx
  have h₁ : -(g.T-r) ≤ (g.rev z).im :=
    by linarith only [(pole_below hz).2.1,hi.2,g.total]
  have h₂ : 0 ≤ (RepairArc.chart (g.T-r) g.α (g.rev z)).re := by
    rw [he,Complex.neg_re]; exact neg_nonneg.mpr hx
  have h₃ : RepairArc.edge (g.T/128) (g.rev z) < 0 := by
    rw [RepairArc.edge_dist,sub_neg]
    exact (sq_lt_sq₀ dist_nonneg hp.le).mpr hz
  have h₄ := RepairArc.shift_disk g.sine.le g.cosine h₁ h₂
    (by linarith only [hi.2,g.total] : g.T/128 ≤ g.T-r) h₃
  rw [he,RepairArc.edge_dist,sub_neg,sq_lt_sq₀ dist_nonneg hp.le] at h₄
  exact h₄

theorem window_trap {A : Set ℂ} (hg : g.Opening β) (hi : r ∈ g.interval)
    (ha : MeasurableSet A)
    (hl : ∀ z ∈ g.zone, g.Regular r z → g.pivot z < r → g.localAt r z ∈ A → z ∈ g.front r)
    (hr : ∀ z : ℂ, ‖z‖ ≤ g.T/16 → 0 ≤ z.re → dist (-z) (pole (g.T-r)) < g.T-r → z ∉ A)
    (hd : ∀ z : ℂ, dist (-z) (pole (g.T/128)) < g.T/128 → z ∉ A) :
    g.Trap (g.T/128) r (g.localAt r ⁻¹' (A ∪ joint r β (g.T-r) β)) := by
  have hp : g.Reserve (g.T/128) := ⟨by linarith only [g.total],by linarith only [g.total]⟩
  have hj := hg.joint_trap hp hi
  rw [preimage_union]
  refine ⟨⟨(ha.preimage (g.measurable_localAt r)).union hj.measurable,?_⟩,
    fun _ hz => Or.inr (hj.inner hz),?_⟩
  · intro z hz he
    rw [mem_union,mem_preimage]
    have hb := hj.agrees z hz he
    refine ⟨fun hv => ?_,fun hv => .inr (hb.mpr hv)⟩
    rcases hv with hv|hv
    · rcases he.1.lt_or_gt with hx|hx
      · exact hl z hz he hx hv
      rw [g.front_right hx]
      apply le_of_not_gt
      intro hh
      exact hr _ (window_norm hg hi hz) (by
        rw [g.local_pivot]; exact (mul_pos (sub_pos.mpr hx) g.sine).le)
          (by rw [g.second_dist]; exact hh) hv
    exact hb.mp hv
  intro z hz hv
  have he : g.localAt r z ∈ A := hv.resolve_right (hj.outer hz)
  obtain ⟨h₁,h₂,h₃⟩ := shifted_ball hg hi hz
  rcases le_total 0 (g.localAt r z).re with hx|hx
  · exact hr _ h₁ hx h₂ he
  exact hd _ (h₃ hx) he

end UniqueCFT.Entropy.Repair.Join
end
