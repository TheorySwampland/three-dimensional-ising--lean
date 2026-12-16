module

public import UniqueCFT.Entropy.Loop.ForceStep
public import UniqueCFT.Entropy.SweepContinuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! A straight boundary through the root has zero averaged pressure,
already at finite window radius. Only a null set of orientations can
place another site on the boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open MeasureTheory Filter Set

/-- Agreement away from the erased root is enough. -/
theorem read_congr {A B : Set Site} {W : Finset Site} (S : Finset Site → ℝ)
    (h : ∀ i ∈ W, i ≠ 0 → (i ∈ A ↔ i ∈ B)) : read S A W = read S B W := by
  have ho : observed A W = observed B W := by
    ext i
    simp only [mem_observed]
    exact and_congr_right fun hi => h i hi.2 hi.1
  have hc : observed Aᶜ W = observed Bᶜ W := by
    ext i
    simp only [mem_observed, Set.mem_compl_iff]
    exact and_congr_right fun hi => not_congr (h i hi.2 hi.1)
  rw [read, read, ho, hc]

theorem read_compl (S : Finset Site → ℝ) (A : Set Site) (W : Finset Site) :
    read S Aᶜ W = -read S A W := by
  rw [read, read, compl_compl, ← neg_div, neg_sub]

theorem finite_horizontal (w : ℂ) (hw : w ≠ 0) :
    {a : Circle | (rotation a w).im = 0}.Finite := by
  let E : Set ℂ := {Complex.mk ‖w‖ 0, Complex.mk (-‖w‖) 0}
  have hE : E.Finite := (finite_singleton _).insert _
  have hi : Function.Injective (fun a : Circle => rotation a w) :=
    fun _ _ he => Circle.ext (mul_right_cancel₀ hw he)
  apply (hE.preimage hi.injOn).subset
  intro a ha
  have hm : (rotation a w).im = 0 := ha
  have hr : |(rotation a w).re| = ‖w‖ := by
    have he : ((rotation a w).re : ℂ) = rotation a w :=
      Complex.ext rfl (Complex.ofReal_im _ |>.trans hm.symm)
    simpa only [Complex.norm_real, Real.norm_eq_abs, LinearIsometryEquiv.norm_map] using
      congrArg norm he
  change rotation a w ∈ E
  rcases le_total 0 (rotation a w).re with hp | hp
  · rw [abs_of_nonneg hp] at hr
    exact Or.inl (Complex.ext hr hm)
  · rw [abs_of_nonpos hp] at hr
    exact Or.inr (Complex.ext (by linarith : (rotation a w).re = -‖w‖) hm)

theorem ae_horizontal : ∀ᵐ a ∂orientation, ∀ i : Site, i ≠ 0 →
    (rotation a (embed i)).im ≠ 0 := by
  rw [ae_all_iff]
  intro i
  by_cases hi : i = 0
  · exact Eventually.of_forall fun _ hn => (hn hi).elim
  have hw : embed i ≠ 0 := fun he => hi (embed_injective (he.trans (map_zero embed).symm))
  have he : ∀ᵐ a ∂orientation, (rotation a (embed i)).im ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using (finite_horizontal _ hw).measure_zero orientation
  exact he.mono fun _ h _ => h

def flat : Set ℂ := {w | w.im < 0}

theorem measurable_flat : MeasurableSet flat :=
  measurableSet_lt Complex.measurable_im measurable_const

theorem flat_integral (S : Finset Site → ℝ) (W : Finset Site) :
    ∫ a, read S (condition flat 0 a) W ∂orientation = 0 := by
  let f := fun a => read S (condition flat 0 a) W
  have he : (∫ a, f a ∂orientation) = -(∫ a, f a ∂orientation) := by
    conv_lhs => rw [← integral_mul_left_eq_self f (-1)]
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_horizontal] with a ha
    dsimp only [f]
    rw [← read_compl]
    apply read_congr
    intro i _ hi
    have hu := ha i hi
    have ht : rotation ((-1 : Circle) * a) (embed i) = -rotation a (embed i) := by
      simp [rotation_apply]
    change (0 + rotation ((-1 : Circle) * a) (embed i)).im < 0 ↔
      ¬(0 + rotation a (embed i)).im < 0
    rw [ht, zero_add, zero_add, Complex.neg_im, neg_lt_zero, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hu.symm⟩
  change (∫ a, f a ∂orientation) = 0
  linarith only [he]

theorem sample_flat {S : Finset Site → ℝ} {M : ℝ} (hb : SiteBound S M) (n : ℕ) :
    sample S n flat 0 = 0 := by
  rw [sample, frameLaw, integral_prod _ (integrable_value hb n measurable_flat 0)]
  simp only [value, flat_integral, integral_zero]

end UniqueCFT.Entropy.Sweep.TwoSided
end
