module

public import UniqueCFT.Geometry.Roll.ExteriorUniform
import Mathlib.Tactic.Linarith

/-! A single exterior neighbourhood works for all admissible rear
arcs. The parameter witness is retained when moving the root. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric

variable {x : ℝ}

def RearCover (x δ : ℝ) : Prop :=
  ∀ d ∈ Icc (3/2:ℝ) 3, ∀ ψ ∈ Icc (3*π/8) (π/2),
    ∀ z ∈ rear d ψ, ∀ w : ℂ, dist w z ≤ δ → 1 < ‖w‖ → w ∈ g x '' rear d ψ

theorem uniform_cover (hx : x ∈ Ioo 0 (1/8)) : ∃ δ : ℝ, 0 < δ ∧ RearCover x δ := by
  let U := {p : Param | ((0:ℝ),p) ∈ early x}
  have ho : IsOpen U := (early_open x).preimage (continuous_const.prodMk continuous_id)
  have ha : arcs ⊆ U := by
    intro p hp
    obtain ⟨φ,hφ,hv⟩ := arc_inside hx hp
    refine ⟨g_den ?_,φ,hφ.1,by simpa using hφ.2,hv⟩
    rw [abs_neg,abs_of_pos hx.1]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hp.1.2.2.1) hx.1.le).trans_lt
      (by linarith only [hx.2])
  obtain ⟨δ,hδ,hU⟩ := compact_arcs.exists_cthickening_subset_open ho ha
  refine ⟨δ,hδ,?_⟩
  intro d hd ψ hψ z hz w hw hn
  have hc := subset_closure hz
  obtain ⟨θ,hθ,ht⟩ := rear_witness hc
  have hp : (d,ψ,z,θ) ∈ arcs := ⟨⟨hd,hψ,mem_closedBall_zero_iff.mpr (rear_bound hd hc),
      hθ.1,hθ.2.trans hψ.2⟩,⟨hθ.2,rear_left hd (by linarith only [hψ.2,pi_pos]) hc⟩,ht⟩
  have he : dist (d,ψ,w,θ) (d,ψ,z,θ) ≤ δ := by
    simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,max_eq_right dist_nonneg] using hw
  have h₁ := hU (mem_cthickening_of_dist_le _ _ δ arcs hp he)
  change ((0:ℝ),d,ψ,w,θ) ∈ early x at h₁
  obtain ⟨hm,φ,hφ,hl,h₂⟩ := h₁
  change (1+(-x:ℝ)*w:ℂ) ≠ 0 at hm
  have h₃ : g (-x) w ∈ sweep d ψ := ⟨φ,⟨hφ,by simpa only [sub_zero] using hl.le⟩,h₂⟩
  have hv : |(-x)| < 1 := by rw [abs_neg,abs_of_pos hx.1]; linarith only [hx.2]
  exact ⟨g (-x) w,⟨h₃,fun hh =>
    ((g_out hv hm).mpr hn).not_ge (mem_closedBall_zero_iff.mp hh)⟩,
    by simpa only [neg_neg] using g_inv hv hm⟩

end UniqueCFT.Geometry.Roll
end
