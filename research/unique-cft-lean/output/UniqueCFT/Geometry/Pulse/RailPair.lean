module

public import UniqueCFT.Geometry.Pulse.Rails
public import UniqueCFT.Geometry.Wedge.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Allow a one-sided change between comparable pairs. The common smaller
pair suffices, since taking the upper rail of the larger pair and the
lower rail of the smaller one preserves the full separation margin.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric

variable {a L : ℝ} {p q : Point}


namespace Rails

variable {s t : Rails a L}

def mixed (h : s ≤ t) : Rails a L where
  g := t.g
  k := s.k
  pos := s.pos
  length := s.length
  g_cont := t.g_cont
  k_cont := s.k_cont
  g_out := t.g_out
  k_out := s.k_out
  gap := by
    obtain ⟨d, hd, he⟩ := t.gap
    exact ⟨d, hd, fun x y => (he x y).trans
      (add_le_add_left (sub_le_sub (h.2 y) (le_refl (t.g x))) _)⟩

theorem le_mixed (h : s ≤ t) : s ≤ mixed h := ⟨h.1, le_rfl⟩

theorem mixed_le (h : s ≤ t) : mixed h ≤ t := ⟨le_rfl, h.2⟩

theorem mixed_upper (h : s ≤ t) : (mixed h).upper = t.upper := rfl

theorem mixed_lower (h : s ≤ t) : (mixed h).lower = s.lower := rfl

private theorem bounded_profile {f : ℝ → ℝ} {c : ℝ}
    (hf : Continuous f) (h : ∀ x, x ∉ Ioo 0 L → f x = c) :
    ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max |c| M, fun x => ?_⟩
  by_cases hx : x ∈ Ioo 0 L
  · exact (hM x (Ioo_subset_Icc_self hx)).trans (le_max_right _ _)
  rw [h x hx]
  exact le_max_left _ _

theorem bounded_g (s : Rails a L) : ∃ M : ℝ, ∀ x, |s.g x| ≤ M :=
  bounded_profile s.g_cont s.g_out

theorem bounded_k (s : Rails a L) : ∃ M : ℝ, ∀ x, |s.k x| ≤ M :=
  bounded_profile s.k_cont s.k_out

theorem subquadratic_g (s : Rails a L) : Subquadratic s.g :=
  s.bounded_g.elim fun _ h => Subquadratic.of_bounded h

theorem subquadratic_k (s : Rails a L) : Subquadratic s.k :=
  s.bounded_k.elim fun _ h => Subquadratic.of_bounded h

/-- The inward side of the lower cut. -/
def lowerInterior (s : Rails a L) : Set Point := shiftRail a ⁻¹' opposite s.k

theorem upper_inside (s : Rails a L) : s.upper ⊆ s.lowerInterior := by
  have e : s.lowerInterior = interior ((reflect ∘ shiftRail a) ⁻¹' raw (-s.k)) := by
    let g : Point ≃ₜ Point :=
      { toFun := reflect ∘ shiftRail a
        invFun := shiftRail (-a) ∘ reflect
        left_inv := by intro x; simp [shiftRail, reflect]
        right_inv := by intro x; simp [shiftRail, reflect]
        continuous_toFun := continuous_reflect.comp (continuous_shiftRail _)
        continuous_invFun := (continuous_shiftRail _).comp continuous_reflect }
    exact g.preimage_interior _
  rw [e]
  refine interior_maximal ?_ s.open_upper
  intro p hp
  have hm : reflect p ∈ region (-s.g) := hp
  have hq : 0 < -p.1 := pos_of_mem hm
  have ha := s.pos
  refine ⟨show 0 < -(p.1 - a) by linarith only [hq, ha], ?_⟩
  intro x
  let y := (a * p.2.1 + -p.1 * x) / (-p.1 + a)
  have he : (p.2.1 - y) ^ 2 / -p.1 + (x - y) ^ 2 / a =
      (p.2.1 - x) ^ 2 / -(p.1 - a) := by
    rw [show -(p.1 - a) = -p.1 + a by ring]
    exact crossing hq ha p.2.1 x
  have hm' : -s.g y ≤ -p.2.2 + (p.2.1 - y) ^ 2 / -p.1 := le_cover hm y
  obtain ⟨δ, hδ, hd⟩ := s.gap
  have hh := hδ.trans_le (hd y x)
  rw [sub_sq_comm y x] at hh
  change -s.k x ≤ -p.2.2 + (p.2.1 - x) ^ 2 / -(p.1 - a)
  linarith only [hm', he, hh]

end Rails

end UniqueCFT.Geometry.Pulse
end
