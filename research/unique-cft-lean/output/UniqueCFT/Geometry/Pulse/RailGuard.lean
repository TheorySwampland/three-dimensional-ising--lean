module

public import UniqueCFT.Geometry.Pulse.RailPair
import Mathlib.Tactic.Linarith

/-!
Lipschitz rail pairs with two stationary shoulders form a directed
family under the common shrinking operation. The shoulders are retained
at the smaller of the two supplied widths.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric

variable {a L : ℝ} {p q : Point}


namespace Rails

structure Guarded (s : Rails a L) : Prop where
  upper : ∃ C : ℝ, ∀ x y, |s.g x - s.g y| ≤ C * |x - y|
  lower : ∃ C : ℝ, ∀ x y, |s.k x - s.k y| ≤ C * |x - y|
  near : ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ L - ε ≤ x → s.g x = 0 ∧ s.k x = a

theorem guarded_flat (ha : 0 < a) (hL : 0 ≤ L) : (flat ha hL).Guarded :=
  ⟨⟨0, fun _ _ => by simp [flat]⟩, ⟨0, fun _ _ => by simp [flat]⟩,
    1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem pair_max {f g : ℝ → ℝ}
    (hf : ∃ C : ℝ, ∀ x y, |f x - f y| ≤ C * |x - y|)
    (hg : ∃ C : ℝ, ∀ x y, |g x - g y| ≤ C * |x - y|) :
    ∃ C : ℝ, ∀ x y, |max (f x) (g x) - max (f y) (g y)| ≤ C * |x - y| := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  have hup (x y) : max (f x) (g x) - max (f y) (g y) ≤ max c d * |x - y| := by
    have hc' := (le_abs_self _).trans ((hc x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left c d) (abs_nonneg _)))
    have hd' := (le_abs_self _).trans ((hd x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right c d) (abs_nonneg _)))
    rw [sub_le_iff_le_add]
    exact max_le (by linarith only [hc', le_max_left (f y) (g y)])
      (by linarith only [hd', le_max_right (f y) (g y)])
  refine ⟨max c d, fun x y => abs_le.mpr ⟨?_, hup x y⟩⟩
  have h := hup y x
  rw [abs_sub_comm] at h
  linarith only [h]

private theorem pair_min {f g : ℝ → ℝ}
    (hf : ∃ C : ℝ, ∀ x y, |f x - f y| ≤ C * |x - y|)
    (hg : ∃ C : ℝ, ∀ x y, |g x - g y| ≤ C * |x - y|) :
    ∃ C : ℝ, ∀ x y, |min (f x) (g x) - min (f y) (g y)| ≤ C * |x - y| := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  obtain ⟨C, hC⟩ := pair_max (f := -f) (g := -g)
    ⟨c, fun x y => by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (f y)] using hc x y⟩
    ⟨d, fun x y => by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm (g y)] using hd x y⟩
  refine ⟨C, fun x y => ?_⟩
  have he (a b : ℝ) : max (-a) (-b) = -min a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h)]
  simpa only [Pi.neg_apply, he, neg_sub_neg, abs_sub_comm (min (f y) (g y))] using hC x y

variable {s t : Rails a L}

theorem Guarded.shared (hs : s.Guarded) (ht : t.Guarded) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ L - ε ≤ x →
      (s.g x = 0 ∧ s.k x = a) ∧ (t.g x = 0 ∧ t.k x = a) := by
  obtain ⟨r, hr, hu⟩ := hs.near
  obtain ⟨u, hu', hv⟩ := ht.near
  refine ⟨min r u, lt_min hr hu', fun x hx => ⟨hu x ?_, hv x ?_⟩⟩
  · exact hx.imp (fun h => h.trans (min_le_left _ _)) (fun h => by linarith [min_le_left r u])
  · exact hx.imp (fun h => h.trans (min_le_right _ _)) (fun h => by linarith [min_le_right r u])

theorem Guarded.smaller (hs : s.Guarded) (ht : t.Guarded) : (s.smaller t).Guarded := by
  obtain ⟨ε, he, hf⟩ := hs.shared ht
  refine ⟨pair_min hs.upper ht.upper, pair_max hs.lower ht.lower, ε, he, ?_⟩
  intro x hx
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hf x hx
  simp [Rails.smaller, h₁,h₂,h₃,h₄]

theorem Guarded.mixed (hs : s.Guarded) (ht : t.Guarded) (h : s ≤ t) :
    (Rails.mixed h).Guarded := by
  obtain ⟨ε, he, hf⟩ := hs.shared ht
  exact ⟨ht.upper, hs.lower, ε, he, fun x hx => ⟨(hf x hx).2.1, (hf x hx).1.2⟩⟩

abbrev GuardedPair (a L : ℝ) := {s : Rails a L // s.Guarded}

theorem guarded_common (s t : GuardedPair a L) : ∃ u, u ≤ s ∧ u ≤ t :=
  ⟨⟨s.val.smaller t.val, s.property.smaller t.property⟩,
    s.val.smaller_left t.val, s.val.smaller_right t.val⟩

end Rails

end UniqueCFT.Geometry.Pulse
end
