module

public import NonzeroQFT.InsertionRowCovariance

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Pi
import NonzeroQFT.OSSymmetry
import NonzeroQFT.OSTensorPower

/-! The two-site covariance envelope for separated nonnegative probes of unit mass. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Domination on open separated regions bounds the actual smeared two-point moment
at the lower bound on the distance between the probe supports. -/
theorem RepresentsJointMeasure.mixedMoment_two_le_of_distance_domination
    {μ : FieldLaw} {M : MomentDistribution} {ρ : Measure (Config 2 2)}
    (hρ : RepresentsJointMeasure M 2 ρ) (hM : RepresentsFieldMoments μ M)
    {A : ℝ} (hA : 0 ≤ A)
    (hdom : ∀ r : ℝ, 0 < r →
      ρ.restrict {z | r < dist (z 0) (z 1)} ≤
        ENNReal.ofReal (A * insertionCovarianceEnvelope r) •
          (volume : Measure (Config 2 2)).restrict {z | r < dist (z 0) (z 1)})
    (f : Fin 2 → RealTest) (hc : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hf : ∀ i x, 0 ≤ f i x) (hmass : ∀ i, (∫ x, f i x) = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x y, f 0 x ≠ 0 → f 1 y ≠ 0 → δ ≤ dist x y) :
    0 ≤ mixedMoment μ f ∧ mixedMoment μ f ≤ A * insertionCovarianceEnvelope δ := by
  let P (z : Config 2 2) : ℝ := ∏ i, f i (z i)
  have hP₀ (z : Config 2 2) : 0 ≤ P z := Finset.prod_nonneg fun i _ => hf i _
  have hcompact : HasCompactSupport P := by
    apply HasCompactSupport.intro'
      (isCompact_univ_pi (fun i => hc i)) (isClosed_set_pi (fun _ _ => isClosed_closure))
    intro z hz
    by_contra hP
    apply hz
    intro i _
    apply subset_tsupport
    exact fun hi => hP (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hcont : Continuous P := continuous_finsetProd _ fun i _ =>
    (f i).continuous.comp (continuous_apply i)
  have hint : Integrable P (volume : Measure (Config 2 2)) :=
    hcont.integrable_of_hasCompactSupport hcompact
  have hPmass : ∫ z, P z = 1 := by
    change (∫ z : Config 2 2, ∏ i, f i (z i)) = 1
    rw [integral_fintype_prod_volume_eq_prod]
    simp only [hmass, Finset.prod_const_one]
  obtain ⟨T, hT⟩ := exists_realTensor 2 f
  have hcoe : (T : Config 2 2 → ℂ) = fun z => (P z : ℂ) := funext hT
  have hTc : HasCompactSupport (T : Config 2 2 → ℂ) := by
    rw [hcoe]
    exact hcompact.comp_left Complex.ofReal_zero
  have hmoment : mixedMoment μ f = ∫ z, P z ∂ρ := by
    have hval := hM.apply_realTensor hT
    rw [(hρ.2 T hTc).2, hcoe, integral_complex_ofReal] at hval
    exact (Complex.ofReal_injective hval).symm
  refine ⟨by rw [hmoment]; exact integral_nonneg hP₀, ?_⟩
  have hlocal (r : ℝ) (hr : 0 < r) (hrδ : r < δ) :
      mixedMoment μ f ≤ A * insertionCovarianceEnvelope r := by
    let U : Set (Config 2 2) := {z | r < dist (z 0) (z 1)}
    let C := ENNReal.ofReal (A * insertionCovarianceEnvelope r)
    have hC : 0 ≤ A * insertionCovarianceEnvelope r := by
      unfold insertionCovarianceEnvelope
      positivity
    have hzero (z : Config 2 2) (hz : z ∉ U) : P z = 0 := by
      by_contra hP
      have hi (i : Fin 2) : f i (z i) ≠ 0 :=
        fun he => hP (Finset.prod_eq_zero (Finset.mem_univ i) he)
      exact hz (hrδ.trans_le (hsep _ _ (hi 0) (hi 1)))
    calc
      mixedMoment μ f = ∫ z in U, P z ∂ρ := by
        rw [hmoment, setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      _ ≤ ∫ z, P z ∂(C • volume.restrict U) := integral_mono_measure (hdom r hr)
        (Eventually.of_forall hP₀) (hint.restrict.smul_measure ENNReal.ofReal_ne_top)
      _ = A * insertionCovarianceEnvelope r := by
        rw [integral_smul_measure, setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hPmass]
        simp [C, ENNReal.toReal_ofReal hC]
  have : (𝓝[<] δ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hδ⟩
  have hlimit : ContinuousAt (fun r => A * insertionCovarianceEnvelope r) δ :=
    continuousAt_const.mul (insertionCovarianceEnvelope_continuousAt hδ.ne')
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds hlimit.tendsto (s := Iio δ))
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[<] δ := nhdsWithin_le_nhds (Ioi_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin (s := Iio δ) (a := δ), hpos] with r hrδ hr
  exact hlocal r hr hrδ

/-- The covariance envelope in terms of two individual probe tests. -/
theorem RepresentsJointMeasure.integral_mul_le_of_distance_domination
    {μ : FieldLaw} {M : MomentDistribution} {ρ : Measure (Config 2 2)}
    (hρ : RepresentsJointMeasure M 2 ρ) (hM : RepresentsFieldMoments μ M)
    {A : ℝ} (hA : 0 ≤ A)
    (hdom : ∀ r : ℝ, 0 < r →
      ρ.restrict {z | r < dist (z 0) (z 1)} ≤
        ENNReal.ofReal (A * insertionCovarianceEnvelope r) •
          (volume : Measure (Config 2 2)).restrict {z | r < dist (z 0) (z 1)})
    {f g : RealTest} (hfc : HasCompactSupport (f : Point 2 → ℝ))
    (hgc : HasCompactSupport (g : Point 2 → ℝ))
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfmass : (∫ x, f x) = 1) (hgmass : (∫ x, g x) = 1)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 → δ ≤ dist x y) :
    let I := ∫ ω, ω f * ω g ∂μ.toMeasure
    0 ≤ I ∧ I ≤ A * insertionCovarianceEnvelope δ := by
  let p : Fin 2 → RealTest := ![f, g]
  have hpc : ∀ i, HasCompactSupport (p i : Point 2 → ℝ) := by
    intro i
    fin_cases i
    · exact hfc
    · exact hgc
  have hp : ∀ i x, 0 ≤ p i x := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  have hpmass : ∀ i, (∫ x, p i x) = 1 := by
    intro i
    fin_cases i
    · exact hfmass
    · exact hgmass
  simpa only [p, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    hρ.mixedMoment_two_le_of_distance_domination hM hA hdom p hpc hp hpmass hδ hsep

/-- The actual selected moment limit satisfies the two-point envelope uniformly over
compact, nonnegative unit-mass probes and every positive gap between their supports. -/
theorem CutoffJointConvergenceAlong.exists_mixedMoment_two_le_of_supportGap
    {ν : CriticalState} {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) (hN : Tendsto N atTop atTop)
    (hIR : SelectionSlidingInfrared ν) {μ : FieldLaw} (hM : RepresentsFieldMoments μ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : Fin 2 → RealTest),
      (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) → (∀ i x, 0 ≤ f i x) →
      (∀ i, (∫ x, f i x) = 1) → ∀ {δ : ℝ}, 0 < δ →
      (∀ x y, f 0 x ≠ 0 → f 1 y ≠ 0 → δ ≤ dist x y) →
      0 ≤ mixedMoment μ f ∧ mixedMoment μ f ≤ A * insertionCovarianceEnvelope δ := by
  obtain ⟨ρ, hρ⟩ := hc.exists_jointMeasure ha.1 2
  obtain ⟨A, hA, hdom⟩ := hc.exists_twoPoint_measure_le hle ha hN hIR hρ
  exact ⟨A, hA, hρ.mixedMoment_two_le_of_distance_domination hM hA.le hdom⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
