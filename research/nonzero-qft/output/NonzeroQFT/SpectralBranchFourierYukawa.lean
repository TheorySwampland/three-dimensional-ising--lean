module

public import NonzeroQFT.SpectralBranchLaplace
public import NonzeroQFT.SpectralYukawa
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The successive Fourier integrals of a Yukawa-regularized kernel coincide with its joint Fourier integral. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open MeasureTheory Set

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem integrable_exp_neg_abs {m : ℝ} (hm : 0 < m) :
    Integrable (fun t : ℝ => Real.exp (-m * |t|)) := by
  have hleft := (integrableOn_exp_mul_Iic hm 0).congr_fun
    (g := fun t : ℝ => Real.exp (-m * |t|))
    (fun t ht => by simp only [abs_of_nonpos (mem_Iic.mp ht), neg_mul_neg]) measurableSet_Iic
  have hright := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm) 0).congr_fun
    (g := fun t : ℝ => Real.exp (-m * |t|))
    (fun t ht => by simp only [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  simpa only [Iic_union_Ioi, integrableOn_univ] using hleft.union hright

private theorem measurable_yukawa_prod (m : ℝ) :
    Measurable (fun x : ℝ × Plane => yukawaSlice m x.1 x.2) := by
  unfold yukawaSlice
  fun_prop

private theorem integrable_yukawa_prod {m : ℝ} (hm : 0 < m) :
    Integrable (fun x : ℝ × Plane => yukawaSlice m x.1 x.2) := by
  refine (integrable_prod_iff (measurable_yukawa_prod m).aestronglyMeasurable).2
    ⟨ae_of_all _ (integrable_yukawaSlice hm), ?_⟩
  have hmass (t : ℝ) : (∫ y, ‖yukawaSlice m t y‖) = Real.exp (-m * |t|) / (2 * m) := by
    simp_rw [Real.norm_of_nonneg (yukawaSlice_nonneg m t _)]
    exact integral_yukawaSlice hm t
  simp_rw [hmass]
  exact (integrable_exp_neg_abs hm).div_const _

/-- A bounded continuous correlation multiplied by a massive Yukawa kernel is integrable in spacetime. -/
theorem integrable_yukawaCorrelation_prod (C : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
    {m M : ℝ} (hm : 0 < m) (hC : ∀ t y, ‖C t y‖ ≤ M)
    (hcont : Continuous fun x : ℝ × EuclideanSpace ℝ (Fin 2) => C x.1 x.2) :
    Integrable (fun x : ℝ × EuclideanSpace ℝ (Fin 2) => yukawaSlice m x.1 x.2 • C x.1 x.2) := by
  refine ((integrable_yukawa_prod hm).mul_const M).mono'
    ((measurable_yukawa_prod m).aestronglyMeasurable.smul hcont.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (yukawaSlice_nonneg m x.1 x.2)]
  exact mul_le_mul_of_nonneg_left (hC x.1 x.2) (yukawaSlice_nonneg m x.1 x.2)

/-- The time transform of the transverse slices equals the spacetime Fourier integral. -/
theorem integral_fourier_yukawaCorrelation (C : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
    {m M : ℝ} (hm : 0 < m) (hC : ∀ t y, ‖C t y‖ ≤ M)
    (hcont : Continuous fun x : ℝ × EuclideanSpace ℝ (Fin 2) => C x.1 x.2)
    (q : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (∫ t, spectralBranchPhase q t * yukawaCorrelationFourier C m t p) =
      ∫ x : ℝ × EuclideanSpace ℝ (Fin 2),
        Complex.exp ((-(q * x.1 + inner ℝ p x.2) : ℝ) * Complex.I) *
          (yukawaSlice m x.1 x.2 • C x.1 x.2) := by
  let P (x : ℝ × Plane) := Complex.exp ((-(q * x.1 + inner ℝ p x.2) : ℝ) * Complex.I)
  have hP : Continuous P := by unfold P; fun_prop
  have hI : Integrable (fun x : ℝ × Plane => P x * (yukawaSlice m x.1 x.2 • C x.1 x.2)) :=
    (integrable_yukawaCorrelation_prod C hm hC hcont).bdd_mul (c := 1)
      hP.aestronglyMeasurable (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  change _ = ∫ x : ℝ × Plane, P x * (yukawaSlice m x.1 x.2 • C x.1 x.2)
    ∂(volume.prod volume)
  rw [integral_prod _ hI]
  apply integral_congr_ae (ae_of_all _ fun t => ?_)
  rw [yukawaCorrelationFourier, ← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [P, spectralBranchPhase, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end NonzeroQFT
