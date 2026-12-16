module

public import UniqueCFT.Selection.Loop.RollShift

/-! Integrated conversion of the two physical radius flows. The same
loop test and the same angular cutoff occur at every finite mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Real Set Filter Entropy Entropy.Sweep Loop
open scoped NNReal

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
  {S : Finset Site → ℝ} {M β h κ : ℝ} {L : ℝ≥0}

theorem Centered.shear_column (hQ : Q.Centered) (H : LoopData P S M) (t : ℝ)
    (hβ : β ∈ Icc (0:ℝ) π) (hL : LipschitzWith L Q.weight) (hh : 0 ≤ h)
    (hw : ∀ z, h*Q.weight z ≤ 1/8) (hk : |κ| ≤ 1) (hl : h*L*|κ| < 1) :
    h/(1+h*L*|κ|) * (Q.column H t).interior β ≤
      (∫ a, Q.arcFlow S t β h κ a ∂Q.rollLaw) ∧
    (∫ a, Q.arcFlow S t β h κ a ∂Q.rollLaw) ≤
      h/(1-h*L*|κ|) * (Q.column H t).interior β := by
  have := contacts_finite
  have := Q.rollBase_finite
  have hi := hQ.arcFlow_integrable H.entropy t β hh hw hk
  have hj := Q.weighted_integrable H.entropy t β
  have ha := hi.integral_prod_left
  have hb := hj.integral_prod_left
  rw [hQ.column_interior H t hβ.2]
  unfold rollLaw at hi hj ⊢
  rw [integral_prod _ hi,integral_prod _ hj,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae (hb.const_mul _) ha
    filter_upwards [Q.rollBase_ae] with a h'
    exact (hQ.shear_slice H.entropy t hβ.1 hL hh hw hk hl h'.1 h'.2).1
  · apply integral_mono_ae ha (hb.const_mul _)
    filter_upwards [Q.rollBase_ae] with a h'
    exact (hQ.shear_slice H.entropy t hβ.1 hL hh hw hk hl h'.1 h'.2).2

theorem Centered.linear_column (hQ : Q.Centered) (H : LoopData P S M) (t : ℝ)
    (hβ : β ∈ Icc (0:ℝ) π) (hL : LipschitzWith L Q.weight) (hh : 0 ≤ h)
    (hw : ∀ z, h*Q.weight z ≤ 1/8) (hk : κ ∈ Icc (0:ℝ) 1) (hl : h*L*κ < 1) :
    h/(1+h*L*κ) * (Q.column H t).interior β ≤
      ∫ a, (∫ s in (0:ℝ)..(h*Q.weight a.2), Roll.interior S (exp (t+a.1.1))
        (a.2.2+κ*s) ((a.2.1-a.2.2)/2-κ*s) a.1.2 β) ∂Q.rollLaw := by
  have he : |-κ| = κ := by rw [abs_neg,abs_of_nonneg hk.1]
  have ht := (hQ.shear_column H t hβ hL hh hw (κ := -κ) (by rw [he]; exact hk.2)
    (by rw [he]; exact hl)).1
  simpa only [arcFlow,he,neg_mul,sub_neg_eq_add,sub_eq_add_neg,neg_neg] using ht

theorem Centered.rolling_column (hQ : Q.Centered) (H : LoopData P S M) (t : ℝ)
    (hβ : β ∈ Icc (0:ℝ) π) (hL : LipschitzWith L Q.weight) (hh : 0 ≤ h)
    (hw : ∀ z, h*Q.weight z ≤ 1/8) (hk : κ ∈ Icc (0:ℝ) 1) (hl : h*L*κ < 1) :
    (∫ a, (∫ s in (0:ℝ)..(h*Q.weight a.2), Roll.interior S (exp (t+a.1.1))
        (a.2.2-κ*s) ((a.2.1-a.2.2)/2+κ*s) a.1.2 β) ∂Q.rollLaw) ≤
      h/(1-h*L*κ) * (Q.column H t).interior β := by
  have he := abs_of_nonneg hk.1
  have ht := (hQ.shear_column H t hβ hL hh hw (κ := κ) (by rw [he]; exact hk.2)
    (by rw [he]; exact hl)).2
  rwa [he] at ht

end UniqueCFT.Selection.AngularProbe
end
