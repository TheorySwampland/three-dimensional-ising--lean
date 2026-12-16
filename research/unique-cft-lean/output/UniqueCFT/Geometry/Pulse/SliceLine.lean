module

public import UniqueCFT.Geometry.Pulse.SliceCausal
public import Mathlib.Topology.MetricSpace.Contracting

/-! A causal line through two points meets every strict global graph.
Its time coordinate is the fixed point of a contraction on the real line.
Consequently regions with disjoint graph shadows are spacelike. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set

variable {p q : Point}

private theorem causal_line (h : ¬spacelike p q) :
    ∃ z : ℝ → ℂ, LipschitzWith 1 z ∧ z (time p) = position p ∧ z (time q) = position q := by
  rw [spacelike_dist, not_lt, dist_eq_norm] at h
  by_cases he : time p - time q = 0
  · rw [he,abs_zero] at h
    exact ⟨fun _ => position p, LipschitzWith.mk_one (fun _ _ => by simp), rfl,
      sub_eq_zero.mp (norm_le_zero_iff.mp h)⟩
  let v := (time p - time q)⁻¹ • (position p - position q)
  have hv : ‖v‖ ≤ 1 := by
    rw [show ‖v‖ = _ from norm_smul _ _, Real.norm_eq_abs, abs_inv,
      inv_mul_le_iff₀ (abs_pos.mpr he), mul_one]
    exact h
  refine ⟨fun t => (t - time q) • v + position q, LipschitzWith.mk_one ?_, ?_, ?_⟩
  · intro s t
    rw [dist_add_right, dist_eq_norm, ← sub_smul, sub_sub_sub_cancel_right,
      norm_smul, Real.dist_eq, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hv
  · unfold v
    simp only [smul_inv_smul₀ he, sub_add_cancel]
  · simp only [sub_self, zero_smul, zero_add]

theorem Slice.common_causal (f : Slice) (h : ¬spacelike p q) :
    ∃ r ∈ f.graph, ¬spacelike p r ∧ ¬spacelike q r := by
  obtain ⟨z,hz,hp,hq⟩ := causal_line h
  have hc : ContractingWith f.speed (f.height ∘ z) :=
    ⟨f.strict, by simpa only [mul_one] using f.lip.comp hz⟩
  let t := ContractingWith.fixedPoint _ hc
  have ht : f.height (z t) = t := hc.fixedPoint_isFixedPt
  refine ⟨atTime t (z t), by simp [graph, ht], ?_, ?_⟩
  · rw [spacelike_dist, time_atTime, position_atTime, not_lt, ← hp, ← Real.dist_eq]
    exact hz.dist_le_mul _ _ |>.trans_eq (by simp)
  · rw [spacelike_dist, time_atTime, position_atTime, not_lt, ← hq, ← Real.dist_eq]
    exact hz.dist_le_mul _ _ |>.trans_eq (by simp)

theorem Slice.spacelike_of_disjoint (f : Slice) {U V : Set Point} (hd : Disjoint U V)
    (hp : ∀ r ∈ f.graph, ¬spacelike p r → r ∈ U)
    (hq : ∀ r ∈ f.graph, ¬spacelike q r → r ∈ V) : spacelike p q := by
  by_contra hn
  obtain ⟨r,hr,h₁,h₂⟩ := f.common_causal hn
  exact disjoint_left.mp hd (hp r hr h₁) (hq r hr h₂)

theorem isOpen_causal_contact {U : Set Point} (h : IsOpen U) :
    IsOpen {q | ∃ p ∈ U, ¬spacelike p q} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro q ⟨p,hp,hn⟩
  let G (r : Point) := p - q + r
  have hg : Continuous G := continuous_const.add continuous_id
  refine ⟨G ⁻¹' U, ?_, h.preimage hg, by simpa [G] using hp⟩
  intro r hr
  exact ⟨G r,hr,by simpa only [G, spacelike, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, add_sub_cancel_right] using hn⟩

end UniqueCFT.Geometry.Pulse
end
