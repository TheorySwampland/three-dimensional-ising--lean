module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogAscent
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Maximizing on a positive superlevel set keeps logarithms away
from singularities. A maximum below the fixed good level would
admit an ascent to a higher superlevel, giving a contradiction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bound (K : Set E) (hK : IsCompact K) (ψ G : E → ℝ) (hc : ContinuousOn ψ K)
    (ho : ∀ x ∈ K, 0 < ψ x → x ∈ interior K)
    (hd : ∀ x ∈ K, 0 < ψ x → DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ G x)
    (hG : ∃ B : ℝ, ∀ x ∈ K, 0 < ψ x → ‖fderiv ℝ G x‖ ≤ B*(1+|Real.log (ψ x)|))
    (hg : ∃ δ c θ : ℝ, 0 < δ ∧ 0 < c ∧ θ < 1 ∧ ∀ x ∈ K, ψ x ∈ Ioc (0:ℝ) δ →
      c*(ψ x)^θ ≤ ‖fderiv ℝ ψ x‖) :
    ∃ C : ℝ, ∀ x ∈ K, 0 < ψ x → |G x| ≤ C := by
  obtain ⟨B,hB⟩ := hG
  obtain ⟨δ,c,θ,hδ,hc',hθ,hs⟩ := hg
  obtain ⟨α,ha,η,hη,hr⟩ := rise (E := E) hc' hθ B
  let H (x : E) := |G x|+(ψ x)^α
  have hH {t : ℝ} (ht : 0 < t) : ContinuousOn H (K ∩ ψ ⁻¹' Ici t) := by
    intro z hz
    have hp : 0 < ψ z := lt_of_lt_of_le ht hz.2
    obtain ⟨hu,hv⟩ := hd z hz.1 hp
    exact (hv.continuousAt.abs.add
      (hu.continuousAt.rpow_const (Or.inl hp.ne'))).continuousWithinAt
  have hk := hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici hK
  obtain ⟨C,hC⟩ := (hk (min δ η)).bddAbove_image (hH (lt_min hδ hη))
  refine ⟨C,fun x hx hp => ?_⟩
  have hx' : x ∈ K ∩ ψ ⁻¹' Ici (ψ x) := ⟨hx,le_rfl⟩
  obtain ⟨y,hy,hy'⟩ := (hk (ψ x)).exists_isMaxOn ⟨x,hx'⟩ (hH hp)
  have hy₁ : 0 < ψ y := hp.trans_le hy.2
  have hh : min δ η ≤ ψ y := by
    by_contra! h
    obtain ⟨h₁,h₂⟩ := hd y hy.1 hy₁
    obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h
    have hu := hr ψ G y ⟨hy₁,h₄.le⟩ h₁ h₂ (hs y hy.1 ⟨hy₁,h₃.le⟩) (hB y hy.1 hy₁)
    obtain ⟨z,⟨hz,hz'⟩,hz''⟩ := (hu.and_eventually
      (mem_interior_iff_mem_nhds.mp (ho y hy.1 hy₁) : ∀ᶠ z in 𝓝 y, z ∈ K)).exists
    exact hz'.not_ge (hy' (show z ∈ K ∩ ψ ⁻¹' Ici (ψ x) from ⟨hz'',le_trans hy.2 hz.le⟩))
  have hl : |G x| ≤ H x := le_add_of_nonneg_right (Real.rpow_nonneg hp.le α)
  exact (hl.trans (hy' hx')).trans (hC ⟨y,⟨hy.1,hh⟩,rfl⟩)

end UniqueCFT.Rigidity.Velocity.LogBound
end
