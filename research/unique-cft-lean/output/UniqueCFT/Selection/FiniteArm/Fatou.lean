module

public import UniqueCFT.Selection.FiniteArm.Average
public import UniqueCFT.Selection.Kernel.Measure

/-!
# Transfer of a positive finite secant

An interior test gives an eventual lower bound at one radius. Fatou
transfers the bound through the logarithmic average, without requiring
a majorant for the moving lattice sequence.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter MeasureTheory Loop Real
open UniqueCFT.Entropy.FiniteArm
open scoped ENNReal

variable {α v : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

private theorem lintegral_lower (hα : 0 < α)
    (hg : ∀ j, Integrable (g j) (timeMeasure α))
    (hl : ∀ᵐ s, ∀ z < f s, ∀ᶠ j in atTop, z < g j s) :
    (∫⁻ s, ENNReal.ofReal (f s) ∂timeMeasure α) ≤
      liminf (fun j => ∫⁻ s, ENNReal.ofReal (g j s) ∂timeMeasure α) atTop := by
  refine le_trans ?_ (lintegral_liminf_le' (fun j => (hg j).aemeasurable.ennreal_ofReal))
  apply lintegral_mono_ae
  filter_upwards [(timeMeasure.ae_iff hα).mpr hl] with s hs
  refine (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mpr ?_
  intro y hy
  have hyf : y ≠ ⊤ := (hy.trans ENNReal.ofReal_lt_top).ne
  have hz : y.toReal < f s := by
    by_contra hn
    exact hy.not_ge (le_trans (ENNReal.ofReal_le_ofReal (not_lt.mp hn))
      (ENNReal.ofReal_toReal hyf).le)
  filter_upwards [hs _ hz] with j hj
  exact ((ENNReal.ofReal_toReal hyf).symm.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hj))

/-- A uniform lattice upper bound gives both integrability of the
limiting reading and the same upper bound on its average. -/
theorem meanBound_of_tests (hα : 0 < α)
    (hm : Measurable f) (hp : ∀ s, 0 ≤ f s)
    (hg : ∀ j, Integrable (g j) (timeMeasure α))
    (hgp : ∀ j, 0 ≤ᵐ[timeMeasure α] g j)
    (hl : ∀ᵐ s, ∀ z < f s, ∀ᶠ j in atTop, z < g j s)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ j, (∫ s, g j s ∂timeMeasure α) ≤ B) :
    MeanBound α f B := by
  have hn : 0 ≤ᵐ[timeMeasure α] f := Eventually.of_forall hp
  have he : (∫⁻ s, ENNReal.ofReal (f s) ∂timeMeasure α) ≤ ENNReal.ofReal B := by
    refine (lintegral_lower hα hg hl).trans (liminf_le_of_frequently_le' ?_)
    apply Frequently.of_forall
    intro j
    rw [← ofReal_integral_eq_lintegral_ofReal (hg j) (hgp j)]
    exact ENNReal.ofReal_le_ofReal (hu j)
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
    (he.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,ENNReal.ofReal_le_ofReal_iff hB,
    timeMeasure.integral hα] at he
  exact ⟨(timeMeasure.integrable_iff hα _).mp hi,he⟩

/-- One-sided Fatou transfer for eventually strict tests. -/
theorem integral_lower (hα : 0 < α)
    (hf : Integrable f (timeMeasure α))
    (hp : 0 ≤ᵐ[timeMeasure α] f)
    (hg : ∀ j, Integrable (g j) (timeMeasure α))
    (hgp : ∀ j, 0 ≤ᵐ[timeMeasure α] g j)
    (hl : ∀ᵐ s, ∀ z < f s, ∀ᶠ j in atTop, z < g j s)
    {a : ℝ} (ha : a < ∫ s, f s ∂timeMeasure α) :
    ∀ᶠ j in atTop, a < ∫ s, g j s ∂timeMeasure α := by
  by_cases ha' : 0 ≤ a
  · have hh : ENNReal.ofReal a < liminf (fun j =>
        ∫⁻ s, ENNReal.ofReal (g j s) ∂timeMeasure α) atTop := by
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha').mpr ha) ?_
      rw [ofReal_integral_eq_lintegral_ofReal hf hp]
      exact lintegral_lower hα hg hl
    filter_upwards [eventually_lt_of_lt_liminf hh] with j hj
    rw [← ofReal_integral_eq_lintegral_ofReal (hg j) (hgp j)] at hj
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha').mp hj
  · exact Eventually.of_forall fun j => (not_le.mp ha').trans_le (integral_nonneg_of_ae (hgp j))

/-- F and Y are the continuum arm and the lattice secant, respectively.
The sequence of physical times is unchanged by this argument. -/
theorem Arms.transfer {F : ℝ → ℝ → ℝ} (hF : Arms α F) (hα : 0 < α)
    (hv : 0 < v) {Y : ℝ → ℝ} {t : ℕ → ℝ}
    (hi : ∀ u, Weighted α Y u) (hn : ∀ u, 0 ≤ Y u)
    (hl : ∀ᵐ s, ∀ z < secant (F (exp s)) (exp s) v, ∀ᶠ j in atTop, z < Y (t j+s))
    {a : ℝ} (ha : a < armMean α F v) :
    ∀ᶠ j in atTop, a ≤ smooth α Y (t j) := by
  have hp : 0 ≤ᵐ[timeMeasure α] (fun s => secant (F (exp s)) (exp s) v) := by
    apply (timeMeasure.ae_iff hα).mpr
    filter_upwards [hF.nonneg] with s hs
    exact div_nonneg (hs _ (mul_pos hv (exp_pos _))) hv.le
  have hf := (timeMeasure.integrable_iff hα _).mpr (hF.integrable v hv)
  have hg (j : ℕ) : Integrable (fun s => Y (t j+s)) (timeMeasure α) :=
    (timeMeasure.integrable_iff hα _).mpr (hi _)
  rw [armMean, ← timeMeasure.integral hα] at ha
  filter_upwards [integral_lower hα hf hp hg
    (fun _ => Eventually.of_forall fun _ => hn _) hl ha] with j hj
  exact hj.le.trans_eq (timeMeasure.smooth hα _ _)

end UniqueCFT.Selection.FiniteArm
end
