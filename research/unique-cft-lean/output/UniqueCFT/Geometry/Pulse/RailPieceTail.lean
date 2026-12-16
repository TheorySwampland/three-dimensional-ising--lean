module

public import UniqueCFT.Geometry.Pulse.CappedEdge
import Mathlib.Tactic.Linarith

/-! A point between the semicircles whose causal shadow misses both
rims cannot reach either planar tail. Convexity of the shadow inside
the closed band also excludes contact at the poles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {R L : ℝ} {p z : Point}

private theorem tail_closure {a : ℝ} {y : ℂ} (hy : y ∈ closure (tailWindow a L)) :
    y.im ∈ Icc 0 a ∧ (y.re ≤ -capWidth a y.im ∨ L + capWidth a y.im ≤ y.re) := by
  have hc : IsClosed {x : ℂ | x.im ∈ Icc 0 a ∧
      (x.re ≤ -capWidth a x.im ∨ L + capWidth a x.im ≤ x.re)} :=
    (isClosed_Icc.preimage Complex.continuous_im).inter
      ((isClosed_le Complex.continuous_re ((continuous_capWidth a).comp Complex.continuous_im).neg).union
        (isClosed_le (continuous_const.add ((continuous_capWidth a).comp Complex.continuous_im))
          Complex.continuous_re))
  refine closure_minimal (s := tailWindow a L) ?_ hc hy
  intro x hx
  exact ⟨⟨hx.1.le,hx.2.1.le⟩,hx.2.2.imp (fun h => h.le) (fun h => h.le)⟩

theorem railFrame_outside_tails (h₀ : |p.2.2| < R) (h₁ : -width R p.2.2 < p.2.1)
    (h₂ : p.2.1 < L + width R p.2.2)
    (hl : ∀ u ∈ Icc (-R) R, spacelike p (rim R false u))
    (hr : ∀ u ∈ Icc (-R) R, spacelike p (cap R true L 0 0 u)) :
    railFrame R p ∈ develop (closure (tailWindow (2*R) L))ᶜ := by
  let K := shadow (railFrame R p) ∩ {x : ℂ | x.im ∈ Icc 0 (2*R)}
  have hc : IsPreconnected K :=
    ((convex_closedBall _ _).inter ((convex_halfSpace_ge Complex.imLm.isLinear 0).inter
      (convex_halfSpace_le Complex.imLm.isLinear (2*R)))).isPreconnected
  have hx : otherFoot (railFrame R p) ∈ K :=
    ⟨otherFoot_mem _,show R-p.2.2 ∈ Icc 0 (2*R) from
      ⟨by linarith only [(abs_lt.mp h₀).2],by linarith only [(abs_lt.mp h₀).1]⟩⟩
  have hv (x : ℂ) (h : x ∈ K) : R-x.im ∈ Icc (-R) R :=
    ⟨by linarith only [h.2.2],by linarith only [h.2.1]⟩
  rw [width_shift] at h₁ h₂
  intro y hy ht
  obtain ⟨hb,he⟩ := tail_closure ht
  have hy' : y ∈ K := ⟨hy,hb⟩
  rcases he with he|he
  · let F (u : ℂ) := u.re + capWidth (2*R) u.im
    have hf : Continuous F := by unfold F; fun_prop
    have ha : 0 ∈ Icc (F y) (F (otherFoot (railFrame R p))) :=
      ⟨by unfold F; linarith only [he],
        show 0 ≤ p.2.1 + capWidth (2*R) (R-p.2.2) by linarith only [h₁]⟩
    obtain ⟨u,hu,hu'⟩ := hc.intermediate_value hy' hx hf.continuousOn ha
    have hu'' : u.re = -capWidth (2*R) u.im := eq_neg_of_add_eq_zero_left hu'
    apply mem_shadow.mp hu.1
    have hs := (spacelike_railFrame R _ _).mpr (hl _ (hv u hu))
    simpa only [railFrame,rim,orient_false,width_shift,sub_sub_cancel,hu'',plane] using hs
  · let F (u : ℂ) := L + capWidth (2*R) u.im - u.re
    have hf : Continuous F := by unfold F; fun_prop
    have ha : 0 ∈ Icc (F y) (F (otherFoot (railFrame R p))) :=
      ⟨sub_nonpos.mpr he,sub_nonneg.mpr h₂.le⟩
    obtain ⟨u,hu,hu'⟩ := hc.intermediate_value hy' hx hf.continuousOn ha
    have hu'' : u.re = L + capWidth (2*R) u.im := (sub_eq_zero.mp hu').symm
    apply mem_shadow.mp hu.1
    have hs := (spacelike_railFrame R _ _).mpr (hr _ (hv u hu))
    simpa [railFrame,cap,width_shift,hu'',plane,add_comm] using hs

theorem railFrame_spacelike_tails (h₀ : |p.2.2| < R) (h₁ : -width R p.2.2 < p.2.1)
    (h₂ : p.2.1 < L + width R p.2.2)
    (hl : ∀ u ∈ Icc (-R) R, spacelike p (rim R false u))
    (hr : ∀ u ∈ Icc (-R) R, spacelike p (cap R true L 0 0 u))
    (hz : z ∈ tails (2*R) L) : spacelike (railFrame R p) z :=
  spacelike_develop (disjoint_compl_left.mono_right subset_closure)
    (railFrame_outside_tails h₀ h₁ h₂ hl hr) hz

end UniqueCFT.Geometry.Pulse
end
