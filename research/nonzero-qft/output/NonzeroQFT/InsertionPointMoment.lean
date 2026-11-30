module

public import NonzeroQFT.HankelBump
public import NonzeroQFT.JointMeasureDensity
import NonzeroQFT.OSSymmetry
import NonzeroQFT.OSTensorPower
import Mathlib.MeasureTheory.Integral.Pi

/-! Shrinking independent unit-mass probes at a continuous separated configuration. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory Metric OsterwalderSchraderAxiom Set
open scoped Topology

/-- Independent, nonnegative unit-mass probes recover the value of a continuous
representative at the center of a separated configuration. The smearing profiles may
vary arbitrarily while each supporting radius tends to zero. -/
theorem tendsto_mixedMoment_of_unitBumpAt
    {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel}
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    {n : ℕ} {x : Config 2 n} (hx : Function.Injective x) (hcont : ContinuousAt (K n) x)
    {ι : Type*} {l : Filter ι} (f : ι → Fin n → RealTest) (r : ι → Fin n → ℝ)
    (hr : ∀ j, Tendsto (fun i => r i j) l (𝓝 0))
    (hbump : ∀ᶠ i in l, ∀ j, IsUnitBumpAt (f i j) (x j) (r i j)) :
    Tendsto (fun i => mixedMoment μ (f i)) l (𝓝 (K n x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsep : ∀ᶠ y in 𝓝 x, Function.Injective y :=
    (isOpen_setOf_injective_config 2 n).mem_nhds hx
  have hnear : ∀ᶠ y in 𝓝 x, dist (K n y) (K n x) < ε / 2 :=
    Metric.tendsto_nhds.mp hcont _ (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hsep.and hnear)
  have hrδ : ∀ᶠ i in l, ∀ j, r i j ≤ δ :=
    eventually_all.mpr fun j => (hr j).eventually_le_const hδ
  filter_upwards [hbump, hrδ] with i hbi hri
  let P (y : Config 2 n) : ℝ := ∏ j, f i j (y j)
  have hPpos (y : Config 2 n) : 0 ≤ P y :=
    Finset.prod_nonneg fun j _ => (hbi j).nonneg _
  have hPsupport : Function.support P ⊆ Metric.closedBall x δ := by
    intro y hy
    apply Metric.mem_closedBall.mpr
    apply (dist_pi_le_iff hδ.le).mpr
    intro j
    have hf : f i j (y j) ≠ 0 := fun h => hy (Finset.prod_eq_zero (Finset.mem_univ j) h)
    exact (Metric.mem_closedBall.mp ((hbi j).support hf)).trans (hri j)
  have hmass : (∫ y, P y) = 1 := by
    unfold P
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [fun j => (hbi j).mass, Finset.prod_const_one]
  obtain ⟨T, hT⟩ := exists_realTensor n (f i)
  have hTval : (T : Config 2 n → ℂ) = fun y => (P y : ℂ) := funext hT
  have hTsupport : tsupport (T : Config 2 n → ℂ) ⊆ Metric.closedBall x δ := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    apply hPsupport
    have hy' : (P y : ℂ) ≠ 0 := by simpa only [Function.mem_support, hTval] using hy
    exact fun h => hy' (by rw [h, Complex.ofReal_zero])
  have hcompact : HasCompactSupport (T : Config 2 n → ℂ) :=
    (isCompact_closedBall x δ).of_isClosed_subset (isClosed_tsupport _) hTsupport
  have hdis : Disjoint (tsupport (T : Config 2 n → ℂ)) (coincidenceLocus 2 n) := by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have h : y ∈ {y : Config 2 n | Function.Injective y} := (hball (hTsupport hy)).1
    rw [setOf_injective_config_eq_compl_coincidenceLocus] at h
    exact h hy'
  obtain ⟨hint, heq⟩ := (hK n).2.2.2 T hcompact hdis
  have hPcont : Continuous P :=
    continuous_finsetProd _ fun j _ => (f i j).continuous.comp (continuous_apply j)
  have hPi : Integrable P volume :=
    hPcont.integrable_of_hasCompactSupport ((isCompact_closedBall x δ).of_isClosed_subset
      isClosed_closure (closure_minimal hPsupport Metric.isClosed_closedBall))
  have hKPi : Integrable (fun y => K n y * P y) volume := by
    refine hint.mono ((hK n).1.mul hPcont.measurable).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    change ‖K n y * P y‖ ≤ ‖(K n y : ℂ) * T y‖
    rw [hT, ← Complex.ofReal_mul, Complex.norm_real]
  have hmoment : mixedMoment μ (f i) = ∫ y, K n y * P y := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simpa only [hTval, ← Complex.ofReal_mul] using (hM.apply_realTensor hT).symm.trans heq
  have hdiff : (∫ y, (K n y - K n x) * P y) = mixedMoment μ (f i) - K n x := by
    simp_rw [sub_mul]
    rw [integral_sub hKPi (hPi.const_mul _), integral_const_mul, hmass, mul_one, hmoment]
  have hsmall (y : Config 2 n) : ‖(K n y - K n x) * P y‖ ≤ ε / 2 * P y := by
    by_cases hy : y ∈ Function.support P
    · have h := (hball (hPsupport hy)).2.le
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hPpos y)]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.dist_eq] using h) (hPpos y)
    · have hzero : P y = 0 := Function.notMem_support.mp hy
      simp [hzero]
  have hnorm := norm_integral_le_of_norm_le (hPi.const_mul (ε / 2)) (Eventually.of_forall hsmall)
  rw [hdiff, integral_const_mul, hmass, mul_one] at hnorm
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  exact hnorm.trans_lt (half_lt_self hε)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
