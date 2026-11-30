module

public import NonzeroQFT.JointMeasureDensity

import Mathlib.MeasureTheory.Integral.Pi
import NonzeroQFT.OSSymmetry
import NonzeroQFT.OSTensorPower

/-! Uniform bounds on mixed moments of separated mass-one probes. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped ENNReal NNReal

/-- The separated-region domination of the joint measure bounds every nonnegative
mass-one probe product supported in that region. The bound depends on the region
and arity, while the bounded region supplies compact support for the joint test. -/
theorem CutoffJointConvergenceAlong.exists_mixedMoment_le_of_separated_massOne
    {ν : CriticalState} {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    {μ : FieldLaw}
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹))
    (hrep : RepresentsFieldMoments μ M) (n R : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin n → RealTest, (∀ i y, 0 ≤ f i y) →
      (∀ i, (∫ y, f i y) = 1) →
      (∀ x : Config 2 n, (∀ i, f i (x i) ≠ 0) → x ∈ separatedConfigRegion n R δ) →
      mixedMoment μ f ≤ C := by
  obtain ⟨ρ, hρ⟩ := hc.exists_jointMeasure ha.1 n
  obtain ⟨C, hC⟩ := hc.measure_le_on_separated_region hle ha hρ R δ hδ
  refine ⟨C, C.coe_nonneg, fun f hf hmass hsep => ?_⟩
  let U := separatedConfigRegion n R δ
  let P (x : Config 2 n) : ℝ := ∏ i, f i (x i)
  have hzero (x : Config 2 n) (hx : x ∉ U) : P x = 0 := by
    classical
    by_contra hp
    apply hx
    apply hsep
    intro i hi
    exact hp (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hcompact : HasCompactSupport P := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0 : Config 2 n) (R : ℝ))
      Metric.isClosed_closedBall
    intro x hx
    apply hzero x
    intro h
    apply hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using h.1.le
  have hcont : Continuous P :=
    continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  have hint : Integrable P (volume : Measure (Config 2 n)) :=
    hcont.integrable_of_hasCompactSupport hcompact
  have hcum : ∫ x, P x = 1 := by
    change (∫ x : Config 2 n, ∏ i, f i (x i)) = 1
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [hmass, Finset.prod_const_one]
  obtain ⟨T, hT⟩ := exists_realTensor n f
  have hcoe : (T : Config 2 n → ℂ) = fun x => (P x : ℂ) := funext hT
  have hTc : HasCompactSupport (T : Config 2 n → ℂ) := by
    rw [hcoe]
    exact hcompact.comp_left Complex.ofReal_zero
  have hmeasure := (hρ.2 T hTc).2
  have hmoment : mixedMoment μ f = ∫ x, P x ∂ρ := by
    have hval := hrep.apply_realTensor hT
    rw [hmeasure, hcoe, integral_complex_ofReal] at hval
    exact (Complex.ofReal_injective hval).symm
  calc
    mixedMoment μ f = ∫ x in U, P x ∂ρ := by
      rw [hmoment, setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    _ ≤ ∫ x, P x ∂((C : ℝ≥0∞) • (volume : Measure (Config 2 n)).restrict U) :=
      integral_mono_measure hC (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hf i _)
        (hint.restrict.smul_measure ENNReal.coe_ne_top)
    _ = C := by
      rw [integral_smul_measure, setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hcum]
      simp

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
