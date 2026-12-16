module

public import UniqueCFT.Geometry.Sector.CausalPrice
public import UniqueCFT.Geometry.Sector.TiltLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! A cone cut is closed under moving causally to the past while
remaining in the open forward light cone. An arbitrarily small move
to the future provides the interior margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Filter Set
open scoped Topology

variable {c a b : ℝ} {p q : Point} {F : Profile}

open Pulse

theorem future_depth (h : ‖position p‖ < time p) : 0 < depth 0 p :=
  ((future_iff p).mpr h).1

theorem future_height (h : ‖position p‖ < time p) : 0 < height 0 p :=
  ((future_iff p).mpr h).2

theorem cone_future (hp : p ∈ cone F) : ‖position p‖ < time p :=
  (future_iff p).mp ⟨cone_depth hp,cone_height hp⟩

theorem cone_of_prior (hp : ‖position p‖ < time p) (hq : ‖position q‖ < time q)
    (h : dist (position p) (position q) < time p - time q) (he : F ≤ price p) :
    q ∈ cone F := by
  apply mem_interior_iff_mem_nhds.mpr
  have hu := continuous_position.norm.continuousAt.eventually_lt
    continuous_time.continuousAt hq
  have hv := (continuous_const.dist continuous_position).continuousAt.eventually_lt
    (continuous_const.sub continuous_time).continuousAt h
  filter_upwards [hu,hv] with z hz hd
  have ht : time z ≤ time p := (sub_pos.mp (dist_nonneg.trans_lt hd)).le
  have hs : ¬ spacelike p z := by
    rw [spacelike_dist,not_lt,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact hd.le
  exact ⟨future_depth hz, future_height hz, he.trans (price_of_light
    (future_depth hp) (future_height hp) (future_depth hz) (future_height hz)
    (light_of_causal ht hs))⟩

theorem exists_future_of_mem (hp : p ∈ cone F) :
    ∃ w ∈ cone F, position w = position p ∧ time p < time w := by
  let f : ℝ → Point := fun u => (p.1-u,p.2.1,p.2.2+u)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 p) := by
    have hf : Continuous f := by unfold f; fun_prop
    simpa only [f,sub_zero,add_zero,Prod.mk.eta] using
      (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨u,hu,he⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually ((isOpen_cone F).eventually_mem hp))).exists
  change 0 < u at hu
  refine ⟨f u,he,?_,?_⟩
  · refine Complex.ext rfl ?_
    simp only [position,f]
    linarith
  · simp only [time,f]
    linarith

theorem cone_of_causal (hp : p ∈ cone F) (hq : ‖position q‖ < time q)
    (h : time q ≤ time p) (hs : ¬ spacelike p q) : q ∈ cone F := by
  obtain ⟨w,hw,he,ht⟩ := exists_future_of_mem hp
  apply cone_of_prior (cone_future hw) hq _ (cone_le hw)
  rw [he]
  rw [spacelike_dist,not_lt,abs_of_nonneg (sub_nonneg.mpr h)] at hs
  exact hs.trans_lt (sub_lt_sub_right ht _)

theorem cone_price_lt (hp : p ∈ cone F) (y : ℝ) : F y < price p y := by
  obtain ⟨d,hd,he⟩ := cone_scale_exhaust hp
  rcases lt_or_ge 0 (F y) with h|h
  · exact (lt_mul_of_one_lt_left h (lt_add_of_pos_right 1 hd)).trans_le (cone_le he y)
  · exact h.trans_lt (price_pos (cone_depth hp) (cone_height hp) y)

end UniqueCFT.Geometry.Sector
end
