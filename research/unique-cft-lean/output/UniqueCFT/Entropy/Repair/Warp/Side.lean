module

public import UniqueCFT.Entropy.Repair.Warp.Local
public import UniqueCFT.Geometry.ArcRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical cap and the four-arc patch give two realizations
of one short pair of tangent circles. The complements are compared
only on the actual outer support disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Real Metric Sweep Sweep.Anchor Geometry Geometry.FourArc Geometry.RepairArc

structure Side (K : Set ℂ) (N s x β : ℝ) : Prop where
  measurable : MeasurableSet K
  inside : ball (pole (N*s)) (N*s) ⊆ K
  outside : ∀ θ ∈ Icc 0 (100*β),
    Disjoint (ball (pole (N*x) + (N*(x+1/10)) • asComplex (normal θ)) (N*(1/10))) K
  near : ∀ w : ℂ, ‖w‖ ≤ 30*β → (N • w ∈ K ↔ smallRegion s x w)

variable {g : Bend} {β b ρ a N r R s x ψ : ℝ} {z : ℂ} {K : Set ℂ}

theorem scaled_disk (hn : 0 < N) (hr : 0 < r) :
    N • z ∈ ball (pole (N*r)) (N*r) ↔ edge r z < 0 := by
  rw [← edge_lower (mul_pos hn hr),edge_scale hn,mul_neg_iff]
  have hp := sq_pos_of_pos hn
  simp only [hp,hp.not_gt,true_and,false_and,or_false]

namespace Section

variable (h : Section g r R s x β b ρ a)
include h

theorem lower (hn : 0 < N) (hψ : ψ ∈ Icc (π/4) (π/2)) :
    Side (lowerSide N (x-2*s) s ψ) N s x β := by
  refine ⟨measurable_lowerSide _ _ _ _,lower_disk hn h.inner h.s_pos hψ,fun θ _ => ?_,?_⟩
  · simpa only [sub_add_cancel] using
      lower_avoid hn h.inner h.s_pos (by norm_num : (0:ℝ)<1/10) θ ψ
  intro w hw
  have hz : ‖N • w‖ ≤ N*s/100 := by
    rw [norm_smul,Real.norm_of_nonneg hn.le,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [hw,h.control.angle_small,h.range.1]) hn.le
  rw [smallRegion]
  by_cases hh : w.re < 0
  · rw [ite_eq_left hh,lower_left hn h.inner h.s_pos hψ hz
      (by simpa only [Complex.smul_re,smul_eq_mul] using mul_neg_of_pos_of_neg hn hh),
      scaled_disk hn h.s_pos]
  rw [ite_eq_right hh,lower_right hn h.inner h.s_pos hψ hz (by
    simpa only [Complex.smul_re,smul_eq_mul] using mul_nonneg hn.le (le_of_not_gt hh)),
    sub_add_cancel,scaled_disk hn h.x_pos]

theorem start (hn : 0 < N) (ha : Ordered a) :
    Side (startSide (FourArc.region (N*(x-2*s)) (N*s) a) N (x-2*s) s a) N s x β := by
  have hp := patch_chart (mul_pos hn h.inner) (mul_pos hn h.s_pos) ha.toTiny
  rw [←hp.body_eq]
  refine ⟨measurable_side (CapGraph.measurable_body _) _ _ _ _ _,?_,?_,?_⟩
  · have hu := hp.support₀ ha
    rw [scale_p₀] at hu
    have hw := branch_support hn h.s_pos.ne' (Or.inr rfl) ha.zero.chart hu
    rw [abs_of_pos h.s_pos] at hw
    exact hw
  · intro θ hθ
    have hh : θ ∈ Icc 0 (a/100) := ⟨hθ.1,by linarith only [hθ.2,h.width]⟩
    have hc := start_avoid hn hp hh (by norm_num : (0:ℝ)<1/10)
      (by linarith only [h.margin]) (by linarith only [h.range.1])
    rwa [sub_add_cancel] at hc
  intro w hw
  rw [smallRegion]
  by_cases hh : w.re < 0
  · have hz : ‖N • w‖ ≤ N*s*a/2 := by
      rw [norm_smul,Real.norm_of_nonneg hn.le,mul_assoc,mul_div_assoc]
      have hu := mul_le_mul_of_nonneg_right h.range.1 ha.pos.le
      exact mul_le_mul_of_nonneg_left (by linarith only [hw,h.width,h.control.angle,hu]) hn.le
    rw [ite_eq_left hh,start_left hn hp hz
      (by simpa only [Complex.smul_re,smul_eq_mul] using mul_neg_of_pos_of_neg hn hh),
      scaled_disk hn h.s_pos]
  rw [ite_eq_right hh,start_right hn hp (by
    simpa only [Complex.smul_re,smul_eq_mul] using mul_nonneg hn.le (le_of_not_gt hh)),
    sub_add_cancel,scaled_disk hn h.x_pos]

theorem near (hk : Side K N s x β) (hz : z ∈ g.zone) :
    center s (theta r g.α) N (N • bend z) ∈ K ↔ oldRegion r R (g.localAt r z) := by
  rw [center_scale,hk.near _ (h.new_bound hz)]
  exact h.classify hz

theorem inside (hn : 0 < N) (hk : Side K N s x β)
    (hz : z ∈ ball (pole (1/1000)) (1/1000)) :
    center s (theta r g.α) N (N • bend z) ∈ K := by
  rw [center_scale]
  apply hk.inside
  rw [scaled_disk hn h.s_pos,edge_lower h.s_pos,mem_ball]
  have hf : RepairArc.chart s (theta r g.α) (pole s) = pole s := by
    rw [chart_eq]
    apply Complex.ext <;> simp [Geometry.CapGraph.turn_re,Geometry.CapGraph.turn_im,pole] <;> ring
  rw [← hf,RepairArc.chart,RepairArc.chart,unit_turn,unit_turn]
  rw [show ∀ u v : ℂ, dist (CapGraph.turn (-(theta r g.α)) u)
      (CapGraph.turn (-(theta r g.α)) v) = dist u v from
    fun u v => (rotation (Circle.exp (- -theta r g.α))).dist_map u v,dist_sub_right]
  rw [h.first]
  exact (Splice.Bent.disk_iff h.r_pos (Splice.Bent.regular (pole_below hz).2.2)).mpr
    (pole_mono (by norm_num) hz (by linarith only [h.small.1]))

theorem outside (hn : 0 < N) (hk : Side K N s x β)
    (hz : g.rev z ∈ ball (pole ρ) ρ) :
    center s (theta r g.α) N (N • bend z) ∉ K := by
  obtain ⟨θ,hθ,hu⟩ := upper_disk h.control.opening h.sum h.small h.large
    ⟨h.control.pos,h.control.reserve.2⟩
  rw [←h.last,←h.first] at hu
  have hi := hu z hz
  rw [center_scale]
  apply disjoint_left.mp (hk.outside θ hθ)
  have he : pole (N*x) = N • pole x := by
    apply Complex.ext <;> simp [pole]
  rw [mem_ball,he,mul_smul,← smul_add,dist_smul₀,Real.norm_of_nonneg hn.le]
  exact mul_lt_mul_of_pos_left hi hn

end Section
end UniqueCFT.Entropy.Repair.Warp
end
