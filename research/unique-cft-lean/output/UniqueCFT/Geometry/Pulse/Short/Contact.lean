module

public import UniqueCFT.Geometry.Pulse.Short.Regular
import Mathlib.Tactic.Linarith

/-! A strictly spacelike graph through a single compact seam cuts the
two open wedges into its positive and negative first-coordinate sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set

variable {p q : Point} {f : Slice} {g : Profile}

def profileEdge (g : Profile) (x : ℝ) : Point := (0,x,g x)

theorem region_test (hp : p ∈ region g) (x : ℝ) : spacelike p (profileEdge g x) := by
  have he : g x < p.2.2 + (p.2.1-x)^2/p.1 := lt_cover hp x
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (pos_of_mem hp)] at he
  simp only [spacelike,profileEdge,sub_zero]
  linarith only [he]

theorem opposite_test (hp : p ∈ opposite g) (x : ℝ) : spacelike p (profileEdge g x) := by
  rw [← reflect_spacelike]
  simpa only [profileEdge,reflect,Pi.neg_apply,neg_zero] using
    region_test (p := reflect p) (g := -g) hp x

theorem compact_region (hc : Continuous g) (hr : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → g x = 0)
    (hp : 0 < p.1) (h : ∀ x, spacelike p (profileEdge g x)) : p ∈ region g := by
  obtain ⟨R,_,hr⟩ := hr
  let F (u : Point) : Point := (u.1,u.2.1+R,u.2.2)
  let k (x : ℝ) := g (x-R)
  have ht : F p ∈ region k := by
    refine mem_region_of_spacelike (L := 2*R) (c := 0)
      (hc.comp (continuous_id.sub continuous_const)) ?_ hp ?_
    · intro x hx
      apply hr
      exact le_of_not_gt fun h' => hx
        ⟨by linarith only [(abs_lt.mp h').1], by linarith only [(abs_lt.mp h').2]⟩
    intro x
    have hh := h (x-R)
    simp only [spacelike,F,k,profileEdge] at hh ⊢
    linarith only [hh]
  refine interior_maximal (show F ⁻¹' region k ⊆ raw g from ?_)
    ((isOpen_region k).preimage (show Continuous F by unfold F; fun_prop)) ht
  intro u hu
  have hu' : F u ∈ region k := hu
  refine ⟨pos_of_mem (p := F u) hu',fun x => ?_⟩
  simpa only [F,k,cover,add_sub_cancel_right,add_sub_add_right_eq_sub] using
    le_cover hu' (x+R)

theorem compact_opposite (hc : Continuous g)
    (hr : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → g x = 0)
    (hp : p.1 < 0) (h : ∀ x, spacelike p (profileEdge g x)) : p ∈ opposite g := by
  obtain ⟨R,hR,hr⟩ := hr
  change reflect p ∈ region (-g)
  refine compact_region hc.neg ⟨R,hR,fun x hx => by rw [Pi.neg_apply,hr x hx,neg_zero]⟩
    (neg_pos.mpr hp) (fun x => ?_)
  simpa only [profileEdge,reflect,Pi.neg_apply,neg_zero] using
    (reflect_spacelike p (profileEdge g x)).mpr (h x)

structure OnGraph (f : Slice) (g : Profile) : Prop where
  regular : Regular g
  seam : ∀ x, profileEdge g x ∈ f.graph

namespace OnGraph

variable (a : OnGraph f g) (hq : q ∈ f.graph)

include a hq

theorem test (hu : q.1 ≠ 0) (x : ℝ) : spacelike q (profileEdge g x) :=
  f.separate hq (a.seam x) (fun he => hu (congrArg Prod.fst he))

theorem pos (hu : 0 < q.1) : q ∈ region g :=
  compact_region a.regular.continuous a.regular.compact hu (a.test hq hu.ne')

theorem neg (hu : q.1 < 0) : q ∈ opposite g :=
  compact_opposite a.regular.continuous a.regular.compact hu (a.test hq hu.ne)

theorem zero (hu : q.1 = 0) : q = profileEdge g q.2.1 := by
  by_contra he
  have hh := f.separate hq (a.seam q.2.1) he
  simp [spacelike,profileEdge,hu] at hh

theorem above (hp : p ∈ region g) (hn : ¬spacelike p q) : 0 < q.1 := by
  rcases lt_trichotomy q.1 0 with hu|hu|hu
  · exact (hn (spacelike_opposite hp (a.neg hq hu))).elim
  · exact (hn ((a.zero hq hu).symm ▸ region_test hp q.2.1)).elim
  · exact hu

theorem below (hp : p ∈ opposite g) (hn : ¬spacelike p q) : q.1 < 0 := by
  rcases lt_trichotomy q.1 0 with hu|hu|hu
  · exact hu
  · exact (hn ((a.zero hq hu).symm ▸ opposite_test hp q.2.1)).elim
  · exact (hn (space_symm (spacelike_opposite (a.pos hq hu) hp))).elim

end OnGraph
end UniqueCFT.Geometry.Pulse.Short
end
