module

public import UniqueCFT.Geometry.Pulse.SliceCone
public import UniqueCFT.Geometry.Pulse.Open
import Mathlib.Tactic.Linarith

/-! The causal shadow of a compact set on a uniformly spacelike graph
is compact. In particular, a relatively open part of the graph has an
open domain of dependence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Metric Set Filter

variable (f : Slice) {p q : Point} {K U : Set Point}

/-- Spatial radius of the shadow of a single point. -/
def shadowRadius (p : Point) : ℝ :=
  |time p - f.height (position p)| / (1 - f.speed)

theorem continuous_shadowRadius : Continuous f.shadowRadius :=
  (continuous_time.sub (f.lip.continuous.comp continuous_position)).abs.div_const _

theorem shadow_dist (hq : q ∈ f.graph) (hc : ¬spacelike p q) :
    dist (position p) (position q) ≤ f.shadowRadius p := by
  rw [spacelike_dist, not_lt, ← Real.dist_eq, ← hq] at hc
  have he := (dist_triangle (time p) (f.height (position p)) (f.height (position q))).trans
    (add_le_add le_rfl (f.lip.dist_le_mul _ _))
  rw [Real.dist_eq (time p) (f.height (position p))] at he
  have hspeed : (f.speed : ℝ) < 1 := f.strict
  rw [shadowRadius, le_div_iff₀ (sub_pos.mpr hspeed)]
  linarith only [hc, he]

theorem compact_causal (h : IsCompact K) :
    IsCompact {q ∈ f.graph | ∃ p ∈ K, ¬spacelike p q} := by
  let b := fun p => ‖position p‖ + f.shadowRadius p
  have hb : Continuous b := continuous_position.norm.add f.continuous_shadowRadius
  obtain ⟨R, hR⟩ := h.exists_bound_of_continuousOn hb.continuousOn
  let g := fun z => atTime (f.height z) z
  have hg : Continuous g := continuous_atTime.comp (f.lip.continuous.prodMk continuous_id)
  let C := K ×ˢ (g '' closedBall 0 R)
  let S := {u : Point × Point | spacelike u.1 u.2}
  have ho : IsOpen S := by
    unfold S spacelike
    exact isOpen_lt continuous_const (by fun_prop)
  have he : {q ∈ f.graph | ∃ p ∈ K, ¬spacelike p q} = Prod.snd '' (C \ S) := by
    ext q
    constructor
    · rintro ⟨hq, p, hp, hc⟩
      have hq' : q ∈ g '' closedBall 0 R := by
        refine ⟨position q, mem_closedBall.mpr ?_, ?_⟩
        · rw [dist_zero_right]
          have hn := norm_le_norm_sub_add (position q) (position p)
          rw [← dist_eq_norm, dist_comm, add_comm] at hn
          exact hn.trans ((add_le_add le_rfl (f.shadow_dist hq hc)).trans
            ((le_abs_self (b p)).trans (hR p hp)))
        · change atTime (f.height (position q)) (position q) = q
          rw [hq, atTime_position]
      exact ⟨(p, q), ⟨⟨hp, hq'⟩, hc⟩, rfl⟩
    · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, hc⟩, rfl⟩
      refine ⟨?_, p, hp, hc⟩
      obtain ⟨z, _, rfl⟩ := hq
      change f.height (position (g z)) = time (g z)
      simp [g]
  rw [he]
  exact ((h.prod ((isCompact_closedBall _ _).image hg)).diff ho).image continuous_snd

theorem open_causal (h : IsOpen U) :
    IsOpen {p | ∀ q ∈ f.graph, ¬spacelike p q → q ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let F := {q ∈ f.graph | ∃ x ∈ closedBall p 1, ¬spacelike x q} \ U
  have hk : IsCompact F := (f.compact_causal (isCompact_closedBall _ _)).diff h
  have hs := isOpen_spacelike_family hk (f := id) continuous_id
  have hm : ∀ q ∈ F, spacelike p q := fun q hq =>
    by_contra fun hn => hq.2 (hp q hq.1.1 hn)
  filter_upwards [closedBall_mem_nhds p one_pos, hs.mem_nhds hm] with x hx hsep
  intro q hq hn
  exact by_contra fun hu => hn (hsep q ⟨⟨hq, x, hx, hn⟩, hu⟩)

theorem graph_mem_causal (hp : p ∈ f.graph) (hu : p ∈ U) :
    ∀ q ∈ f.graph, ¬spacelike p q → q ∈ U := by
  intro q hq hn
  exact (not_not.mp (fun he => hn (f.separate hp hq he))) ▸ hu

end UniqueCFT.Geometry.Pulse.Slice
end
