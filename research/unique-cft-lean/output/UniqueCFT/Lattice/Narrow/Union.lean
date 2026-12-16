module

public import UniqueCFT.Lattice.Narrow.Family
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith

/-! Finite collections of separating curves can be covered by one curve.
Straight connectors cost a fixed amount of length and impose no condition
on the position of the opposite endpoint. -/

@[expose] public section
namespace UniqueCFT.Narrow.CurveCover

open Set

variable {A B : Set ℂ}

private theorem append_bv {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : BoundedVariationOn f (Icc a b)) (h₂ : BoundedVariationOn f (Icc b c)) :
    BoundedVariationOn f (Icc a c) := by
  have h := eVariationOn.Icc_add_Icc f hab hbc (Set.mem_univ b)
  simp only [Set.univ_inter] at h
  rw [BoundedVariationOn, ← h]
  exact ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩

/-- The image of a straight segment is an admissible separator. -/
theorem segment (z w : ℂ) : CurveCover (_root_.segment ℝ z w) := by
  rw [segment_eq_image']
  exact smooth zero_le_one (by fun_prop)

/-- Insert a linear connector between the final and initial points. -/
theorem union (ha : CurveCover A) (hb : CurveCover B) : CurveCover (A ∪ B) := by
  obtain ⟨f, a, b, hab, hf, hA⟩ := ha
  obtain ⟨g, c, d, hcd, hg, hB⟩ := hb
  let e := b + 1 + (d - c)
  let φ := fun t : ℝ => c + (t - (b + 1))
  let bridge := fun t : ℝ => f b + (t - b) • (g c - f b)
  let γ := fun t : ℝ => if t ≤ b then f t else if t ≤ b + 1 then bridge t else g (φ t)
  have he : b + 1 ≤ e := by unfold e; linarith
  have h₁ : EqOn γ f (Icc a b) := fun _ ht => ite_eq_left ht.2
  have h₂ : EqOn γ bridge (Icc b (b + 1)) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simp [γ, bridge]
    · simp only [γ, ite_eq_right h.not_ge, ite_eq_left ht.2]
  have h₃ : EqOn γ (g ∘ φ) (Icc (b + 1) e) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simp [γ, bridge, φ]
    · simp only [γ, ite_eq_right h.not_ge,
        ite_eq_right (show ¬t ≤ b by linarith), Function.comp_apply]
  have hv : BoundedVariationOn γ (Icc a b) := by
    unfold BoundedVariationOn
    rwa [eVariationOn.congr h₁]
  have hw : BoundedVariationOn γ (Icc b (b + 1)) := by
    unfold BoundedVariationOn
    rw [eVariationOn.congr h₂]
    exact boundedVariationOn_smooth (by unfold bridge; fun_prop)
  have hx : BoundedVariationOn γ (Icc (b + 1) e) := by
    unfold BoundedVariationOn
    rw [eVariationOn.congr h₃]
    refine ne_top_of_le_ne_top hg (eVariationOn.comp_le_of_monotoneOn g φ ?_ ?_)
    · intro t _ t' _ htt'
      unfold φ
      linarith
    · intro t ht
      unfold φ
      unfold e at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨γ, a, e, by linarith, append_bv hab (by linarith) hv
    (append_bv (le_add_of_nonneg_right zero_le_one) he hw hx), ?_⟩
  intro z hz
  rcases hz with ha | hb
  · obtain ⟨t, ht, rfl⟩ := hA ha
    exact ⟨t, ⟨ht.1, ht.2.trans (by linarith)⟩, h₁ ht⟩
  · obtain ⟨t, ht, rfl⟩ := hB hb
    have ht' : b + 1 + (t - c) ∈ Icc (b + 1) e :=
      ⟨by linarith [ht.1], by unfold e; linarith [ht.2]⟩
    refine ⟨_, ⟨(show a ≤ b + 1 by linarith).trans ht'.1, ht'.2⟩, (h₃ ht').trans ?_⟩
    simp [φ]

/-- Finite unions allow a separator with any finite number of components. -/
theorem biUnion {ι : Type*} (I : Finset ι) {f : ι → Set ℂ}
    (h : ∀ i ∈ I, CurveCover (f i)) : CurveCover (⋃ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using empty
  | @insert i I hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end UniqueCFT.Narrow.CurveCover
