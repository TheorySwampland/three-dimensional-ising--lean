module

public import UniqueCFT.Geometry.Pulse.Short.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation without creating new support

A tent lowered at its apex lies below the given profile everywhere.
Taking finite maxima therefore preserves every zero and every pointwise
upper bound, including a parabolic bound tied to a particular frame.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set

variable {f : Profile} {ε : ℝ}

private theorem single (hc : Continuous f) (hf : 0 ≤ f)
    (he : 0 < ε) (z : ℝ) : ∃ g : Profile, Roof g ∧ g ≤ f ∧ f z < g z + ε := by
  have hz : 0 ≤ f z := hf z
  obtain ⟨d,hd,hh⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := z)) (ε/2) (half_pos he)
  let k := (f z + 1)/d
  let b := max 0 (f z-ε/2)
  have hp : 0 < k := div_pos (by linarith only [hz]) hd
  have hb : b ≤ f z := max_le hz (sub_le_self _ (half_pos he).le)
  refine ⟨tent z b k,Roof.hat (le_max_left _ _) hp,?_,?_⟩
  · intro x
    refine max_le (hf _) ?_
    rcases lt_or_ge |x-z| d with ht|ht
    · have h₁ := hh (x := x) (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at h₁
      refine (sub_le_self _ (mul_nonneg hp.le (abs_nonneg _))).trans ?_
      exact max_le (hf _) (by linarith only [(abs_lt.mp h₁).1])
    · have h₁ : f z + 1 ≤ k * |x-z| := by
        simpa only [k,div_mul_cancel₀ _ hd.ne'] using mul_le_mul_of_nonneg_left ht hp.le
      exact le_trans (by linarith only [hb,h₁] : b-k*|x-z| ≤ 0) (hf _)
  · simp only [tent,sub_self,abs_zero,mul_zero,sub_zero,max_eq_right
      (show 0 ≤ b from le_max_left _ _)]
    exact lt_of_lt_of_le (show f z < f z-ε/2 + ε by linarith only [he])
      (add_le_add_left (le_max_right _ _) _)

private theorem finite (g : ℝ → Profile) (hg : ∀ z, Roof (g z))
    (hf : 0 ≤ f) (hu : ∀ z, g z ≤ f) (F : Finset ℝ) :
    ∃ r, Roof r ∧ r ≤ f ∧ ∀ z ∈ F, g z ≤ r := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,Roof.zero,hf,by simp⟩
  | @insert z F _ ih =>
    obtain ⟨r,hr,h₁,h₂⟩ := ih
    refine ⟨_,Roof.join (hg z) hr,fun x => max_le (hu z x) (h₁ x),?_⟩
    intro w hw x
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact le_max_left _ _
    exact (h₂ _ hw x).trans (le_max_right _ _)

theorem minorant (hc : Continuous f) (hs : Subquadratic f) (hf : 0 ≤ f)
    (he : 0 < ε) : ∃ r, Roof r ∧ r ≤ f ∧ ∀ x, f x-r x ≤ ε*(1+x^2) := by
  obtain ⟨R,hR⟩ := hs ε he
  choose g hg hu hz using single hc hf he
  let U (z : ℝ) := {x | f x < g z x + ε}
  have ho (z : ℝ) : IsOpen (U z) := isOpen_lt hc ((hg z).continuous.add continuous_const)
  have hv : Icc (-R) R ⊆ ⋃ z, U z := fun x _ => mem_iUnion.mpr ⟨x,hz x⟩
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover U ho hv
  obtain ⟨r,hr,hu,hh⟩ := finite g hg hf hu F
  refine ⟨r,hr,hu,fun x => ?_⟩
  rcases le_total R |x| with hx|hx
  · exact (sub_le_self _ (hr.nonneg _)).trans ((le_abs_self _).trans (hR _ hx))
  obtain ⟨z,hv⟩ := mem_iUnion.mp (hF (abs_le.mp hx))
  obtain ⟨hz',hv⟩ := mem_iUnion.mp hv
  change f x < g z x + ε at hv
  linarith only [hv,hh z hz' x,mul_nonneg he.le (sq_nonneg x)]

theorem regular_roof (hf : Roof f) : Regular f :=
  ⟨hf.continuous,hf.compact,hf.slope⟩

end UniqueCFT.Geometry.Pulse.Short
end
