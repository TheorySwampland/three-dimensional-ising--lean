module

public import UniqueCFT.Geometry.Pulse.SliceCausal
import Mathlib.Tactic.Linarith

/-! A point on the graph outside a closed arm is strictly spacelike
to the entire closure. In case of null contact, moving the graph point
towards the contact makes the inequality strict in the opposite direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Set Filter
open scoped Topology

variable {p q : Point} {U : Set Point} {F : Slice}

private theorem closure_weak (hc : ∀ x ∈ U, ∀ z ∈ F.graph, ¬spacelike x z → z ∈ U)
    (hp : p ∈ closure U) (hq : q ∈ F.graph) (hu : q ∉ U) :
    dist (time p) (time q) ≤ dist (position p) (position q) := by
  have h : IsClosed {x | dist (time x) (time q) ≤ dist (position x) (position q)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ h hp
  intro x hx
  have he : spacelike x q := by_contra fun hn => hu (hc _ hx _ hq hn)
  rw [spacelike_dist,← Real.dist_eq] at he
  exact he.le

theorem separate_closure (hc : ∀ x ∈ U, ∀ z ∈ F.graph, ¬spacelike x z → z ∈ U)
    (hp : p ∈ closure U) (hq : q ∈ F.graph) (hu : q ∉ closure U) :
    spacelike p q := by
  have h₀ := closure_weak hc hp hq (fun h => hu (subset_closure h))
  have hd : 0 < dist (position p) (position q) := by
    rw [dist_pos]
    intro he
    have ht := dist_le_zero.mp (h₀.trans_eq (by rw [he,dist_self]))
    have h : p = q := by rw [← atTime_position p,he,ht,atTime_position]
    exact hu (h ▸ hp)
  let z (t : ℝ) := t • (position p - position q) + position q
  let y (t : ℝ) := atTime (F.height (z t)) (z t)
  have hz : Continuous z := by unfold z; fun_prop
  have hy : Continuous y := continuous_atTime.comp ((F.lip.continuous.comp hz).prodMk hz)
  have he : y 0 = q := by simp [y,z,(show F.height (position q) = time q from hq)]
  have hem : y 0 ∈ (closure U)ᶜ := by rwa [he]
  have ev := (hy.tendsto 0).eventually (isClosed_closure.isOpen_compl.eventually_mem hem)
  have ev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds one_pos).filter_mono
      nhdsWithin_le_nhds)
  obtain ⟨t,hU,ht,ht'⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and ev').exists
  have hy' : y t ∈ F.graph := by simp [graph,y]
  have h₁ := closure_weak hc hp hy' (fun h => hU (subset_closure h))
  have h₂ : dist (time (y t)) (time q) ≤ F.speed * dist (z t) (position q) := by
    rw [← hq]
    simpa only [y,time_atTime] using F.lip.dist_le_mul (z t) (position q)
  have ha : dist (z t) (position q) = t * dist (position p) (position q) := by
    unfold z
    rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,dist_eq_norm]
  have sub_smul_one : (1-t) • (position p - position q) =
      (position p - position q) - t • (position p - position q) := by rw [sub_smul,one_smul]
  have hb : dist (position p) (position (y t)) = (1-t) * dist (position p) (position q) := by
    rw [show position (y t) = z t from position_atTime _ _,dist_eq_norm]
    unfold z
    rw [sub_add_eq_sub_sub_swap,← sub_smul_one,norm_smul,
      Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht'),dist_eq_norm]
  rw [ha] at h₂
  rw [hb] at h₁
  have h₃ := h₂.trans_lt (mul_lt_of_lt_one_left (mul_pos ht hd)
    (show (F.speed : ℝ) < 1 from F.strict))
  rw [spacelike_dist,← Real.dist_eq]
  exact (dist_triangle _ (time (y t)) _).trans_lt
    ((add_lt_add_of_le_of_lt h₁ h₃).trans_eq (by ring))

end UniqueCFT.Geometry.Pulse.Slice
end
