module

public import UniqueCFT.Geometry.Pulse.FlatApproximation
import Mathlib.Tactic.Linarith

/-! The compact causal projection of a spacetime set remains inside
the target open region after a sufficiently close finite approximation
of its Cauchy graph. Only one bounded spatial window is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Metric Set Filter
open scoped Topology

variable (f : Slice) {K V : Set Point}

private theorem common_radius (hk : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ g : Slice, g.speed = f.speed →
      dist (f.height 0) (g.height 0) < 1 →
      ∀ p ∈ K, ∀ q ∈ g.graph, ¬ spacelike p q → position q ∈ closedBall 0 R := by
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn
    (continuous_position.norm.add continuous_time.abs).continuousOn
  have hspeed : (f.speed : ℝ) < 1 := f.strict
  refine ⟨(max 0 B + |f.height 0| + 1) / (1 - f.speed),
    div_nonneg (by positivity) (sub_nonneg.mpr hspeed.le), ?_⟩
  intro g he h0 p hp q hq hh
  have h₁ : ‖position p‖ + |time p| ≤ max 0 B :=
    ((le_abs_self _).trans (hB p hp)).trans (le_max_right _ _)
  have hh' := g.lip.dist_le_mul (position q) 0
  rw [he, dist_zero_right, hq, Real.dist_eq] at hh'
  rw [Real.dist_eq] at h0
  have h₂ : |time q| ≤ f.speed * ‖position q‖ + 1 + |f.height 0| := by
    have hx := abs_sub_le (time q) (g.height 0) (f.height 0)
    have hy := norm_le_norm_sub_add (time q) (f.height 0)
    simp only [Real.norm_eq_abs] at hy
    rw [abs_sub_comm (g.height 0)] at hx
    linarith
  rw [spacelike_dist, not_lt] at hh
  have h₃ := norm_le_norm_sub_add (position q) (position p)
  rw [← dist_eq_norm, dist_comm] at h₃
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ (sub_pos.mpr hspeed)]
  linarith only [h₁, h₂, h₃, hh, abs_sub (time p) (time q)]

private theorem causal_margin (hk : IsCompact K) (ho : IsOpen V)
    (hf : ∀ p ∈ K, ∀ q ∈ f.graph, ¬ spacelike p q → q ∈ V) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, |d| < ε →
      ∀ x ∈ K ×ˢ closedBall (0 : ℂ) R, spacelike x.1 (atTime (f.height x.2 + d) x.2) ∨
        atTime (f.height x.2 + d) x.2 ∈ V := by
  have ha : ∀ᶠ d : ℝ in 𝓝 0, ∀ x ∈ K ×ˢ closedBall (0 : ℂ) R,
      spacelike x.1 (atTime (f.height x.2 + d) x.2) ∨ atTime (f.height x.2 + d) x.2 ∈ V := by
    apply (hk.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
    intro x hx
    let Q (y : ℝ × Point × ℂ) := atTime (f.height y.2.2 + y.1) y.2.2
    have hQ : Continuous Q := continuous_atTime.comp
      (((f.lip.continuous.comp continuous_snd.snd).add continuous_fst).prodMk continuous_snd.snd)
    have hU : IsOpen {y : ℝ × Point × ℂ | spacelike y.2.1 (Q y) ∨ Q y ∈ V} := by
      rw [Set.ofPred_or]
      apply IsOpen.union _ (ho.preimage hQ)
      unfold spacelike
      exact isOpen_lt continuous_const (by fun_prop)
    apply hU.eventually_mem
    exact or_iff_not_imp_left.mpr (fun hn => hf x.1 hx.1 (Q (0,x))
      (by simp [Q, graph]) hn)
  obtain ⟨ε, he, hm⟩ := Metric.eventually_nhds_iff.mp ha
  exact ⟨ε, he, fun d hd => hm (by rwa [Real.dist_eq, sub_zero])⟩

theorem flat_causal (hk : IsCompact K) (ho : IsOpen V)
    (hf : ∀ p ∈ K, ∀ q ∈ f.graph, ¬ spacelike p q → q ∈ V) :
    ∃ (I : Finset Flat) (g : Slice), Flat.Pieces I g.speed g.height ∧
      ∀ p ∈ K, ∀ q ∈ g.graph, ¬ spacelike p q → q ∈ V := by
  obtain ⟨R, hR, hs⟩ := f.common_radius hk
  obtain ⟨ε, hε, h⟩ := f.causal_margin hk ho hf R
  obtain ⟨I, g, he, hI, hclose⟩ := f.exists_flat_approximation (isCompact_closedBall 0 R)
    (lt_min hε one_pos)
  refine ⟨I, g, he.symm ▸ hI, ?_⟩
  intro p hp q hq hn
  have hv := hs g he ((hclose _ (mem_closedBall_self hR)).trans_le (min_le_right _ _))
    p hp q hq hn
  have hd := (hclose _ hv).trans_le (min_le_left _ _)
  rw [dist_comm, Real.dist_eq, hq] at hd
  have hr := h _ hd (p,position q) ⟨hp,hv⟩
  change spacelike p (atTime (f.height (position q) + (time q - f.height (position q))) (position q)) ∨
    atTime (f.height (position q) + (time q - f.height (position q))) (position q) ∈ V at hr
  rw [add_sub_cancel, atTime_position] at hr
  exact hr.resolve_left hn

end UniqueCFT.Geometry.Pulse.Slice
end
