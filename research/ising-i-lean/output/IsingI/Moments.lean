module

public import IsingI.Comparison
public import IsingI.Probe
public import NonzeroQFT.OSGrowth
import NonzeroQFT.WickGrowth
import NonzeroQFT.CurrentStep
import NonzeroQFT.MomentWeighted
import NonzeroQFT.MomentNormalization
import NonzeroQFT.Center
import NonGaussianQFT.ProbeRescaling
import NonzeroQFT.HermiteCompactness
import NonzeroQFT.OSTensorPower
import NonzeroQFT.OSCutoffProduct

/-! Moment bounds on arbitrary positive meshes. Compare the coefficients and
insertion weights of the cutoff correlations with the reciprocal-grid bounds,
then pass to the limit along the original sequence. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open scoped Topology NNReal

section Growth

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A lower bound on the ratio of meshes compares the two decay weights.
The loss depends on the weight exponent and the ratio bound only. -/
private theorem decay_le {a b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : δ * b ≤ a) (s : ℕ) (x : Site) :
    insertionDecay s (latticePoint a x) ≤
      (δ ^ s)⁻¹ * insertionDecay s (latticePoint b x) := by
  unfold insertionDecay
  rw [← mul_inv, ← mul_pow]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one, Finset.mul_sum]
  refine add_le_add (pow_le_one₀ hδ.le hδ') (Finset.sum_le_sum fun i _ => ?_)
  change δ ^ 2 * (b * (x i : ℝ)) ^ 2 ≤ (a * (x i : ℝ)) ^ 2
  rw [← mul_pow, ← mul_assoc, mul_pow, mul_pow a]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hδ hb).le h _) (sq_nonneg _)

/-- The change of units and the change of lattice spacing cost one fixed
factor per insertion, uniformly over the position of every site. -/
private theorem weighted_term_le (ν : CriticalState) (p q : NormalizationProbe)
    {a b δ C : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hC : 0 < C)
    (hab : δ * b ≤ a)
    (hz : (normalization ν p a)⁻¹ * a ^ 3 ≤ C * ((normalization ν q b)⁻¹ * b ^ 3))
    (s : ℕ) {n : ℕ} (z : Fin n → Site) :
    ‖cutoffSpinCorrelation ν p a z‖ * ∏ i, insertionDecay s (latticePoint a (z i)) ≤
      (C * (δ ^ s)⁻¹) ^ n *
        (‖cutoffSpinCorrelation ν q b z‖ * ∏ i, insertionDecay s (latticePoint b (z i))) := by
  have hca : 0 ≤ (normalization ν p a)⁻¹ * a ^ 3 :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pow_nonneg ha.le _)
  have hcb : 0 ≤ (normalization ν q b)⁻¹ * b ^ 3 :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pow_nonneg hb.le _)
  have hcorr : ‖cutoffSpinCorrelation ν p a z‖ ≤ C ^ n * ‖cutoffSpinCorrelation ν q b z‖ := by
    unfold cutoffSpinCorrelation
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hca _),
      Real.norm_of_nonneg (pow_nonneg hcb _), ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hca hz n) (norm_nonneg _)
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => show 0 ≤ insertionDecay s (latticePoint a (z i)) by
      unfold insertionDecay
      positivity)
    (fun i _ => decay_le hb hδ hδ' hab s (z i))
  rw [Finset.prod_mul_distrib, Fin.prod_const] at hprod
  rw [mul_pow, mul_mul_mul_comm (C ^ n)]
  exact mul_le_mul hcorr hprod (Finset.prod_nonneg fun _ _ => by
    unfold insertionDecay
    positivity) (by positivity)

/-- Transfer the reciprocal-integer estimate to a comparable sequence
of real spacings, with no monotonicity required on either sequence. -/
private theorem growth_of_comparison (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) (N : ℕ → ℕ) {δ C : ℝ}
    (hN : ∀ j, 0 < N j) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hC : 0 < C)
    (hcmp : ∀ᶠ j in atTop, δ ≤ a j * (N j : ℝ) ∧
      (normalization ν p (a j))⁻¹ * (a j) ^ 3 ≤
        C * ((normalization ν selectionProbe (N j : ℝ)⁻¹)⁻¹ * ((N j : ℝ)⁻¹) ^ 3)) :
    WeightedCorrelationGrowth ν p a := by
  obtain ⟨s, D, hs, hD, h⟩ :=
    (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hN
  refine ⟨s, C * (δ ^ s)⁻¹ * D, hs, by positivity, fun n hn => ?_⟩
  filter_upwards [h n hn, hcmp] with j hj hc
  have hNj : 0 < (N j : ℝ) := Nat.cast_pos.mpr (hN j)
  have hratio : δ * (N j : ℝ)⁻¹ ≤ a j := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hNj).mpr hc.1
  intro A
  rw [mul_pow, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hj A) (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => weighted_term_le ν p selectionProbe (ha j)
    (inv_pos.mpr hNj) hδ hδ' hC hratio hc.2 s z

end Growth

section Compactness

open ConstructiveQFT.OsterwalderSchraderAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A single continuous seminorm controls the prescribed polynomial decay. -/
private theorem exists_decay_seminorm (s : ℕ) :
    ∃ q : Seminorm ℝ RealTest, Continuous q ∧
      ∀ (f : RealTest) x, ‖f x‖ ≤ q f * insertionDecay s x := by
  let q : Seminorm ℝ RealTest :=
    (Finset.Iic (s, 0)).sup (fun i => SchwartzMap.seminorm ℝ i.1 i.2)
  let C : ℝ≥0 := ⟨(2 : ℝ) ^ s * 2 ^ s, by positivity⟩
  have hq : Continuous q :=
    (schwartz_withSeminorms ℝ (Point 2) ℝ).continuous_finsetSup_seminorm _
  refine ⟨C • q, continuous_const.mul hq, fun f x => ?_⟩
  have hs : (∑ i, (x i) ^ 2) ≤ 3 * ‖x‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
      _ = _ := by simp
  have hroot : Real.sqrt (1 + ∑ i, (x i) ^ 2) ≤ 2 * (1 + ‖x‖) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg x]⟩
  have hf : (1 + ‖x‖) ^ s * ‖f x‖ ≤ 2 ^ s * q f := by
    simpa [q] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (s, 0)) (k := s) (n := 0) le_rfl le_rfl f x
  unfold insertionDecay
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ (2 * (1 + ‖x‖)) ^ s * ‖f x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot _) (norm_nonneg _)
    _ = 2 ^ s * ((1 + ‖x‖) ^ s * ‖f x‖) := by rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ s * (2 ^ s * q f) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- At order two the weighted correlation estimate controls the variance by
the square of the same seminorm for every real Schwartz test. -/
private theorem variance_bound (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) (s : ℕ) (B : ℝ)
    (hb : ∀ A : Finset (Fin 2 → Site),
      ∑ z ∈ A, ‖cutoffSpinCorrelation ν p a z‖ *
        ∏ i, insertionDecay s (latticePoint a (z i)) ≤ B)
    (q : Seminorm ℝ RealTest) (hq : ∀ (f : RealTest) x, ‖f x‖ ≤ q f * insertionDecay s x)
    (f : RealTest) :
    (∫ ω : TemperedField, (ω f) ^ 2 ∂(probeFieldLaw ν p a).toMeasure) ≤ B * (q f) ^ 2 := by
  obtain ⟨t, ht⟩ := exists_realTensor 2 (fun _ => f)
  have h := hasSum_cutoffSpinCorrelation ν.val p a t
    (summable_norm_joint_latticePoint ha 2 t)
  rw [cutoffJointMoment_eq_mixedMoment ν.val p (isMagnetizationAtMesh ha)
    (fun _ => f) t ht] at h
  have hb' : ‖(mixedMoment (probeFieldLaw ν p a) (fun _ : Fin 2 => f) : ℂ)‖ ≤
      B * (q f) ^ 2 := by
    apply le_of_tendsto h.norm
    refine Eventually.of_forall fun A => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb A) (sq_nonneg _))
    rw [Finset.sum_mul]
    apply norm_sum_le_of_le
    intro z _
    rw [norm_mul, Complex.norm_real, ht, Complex.norm_real, norm_prod, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => norm_nonneg (f (latticePoint a (z i))))
      (fun i _ => hq f (latticePoint a (z i)))
    rw [Finset.prod_mul_distrib, Fin.prod_const, mul_comm] at hprod
    exact hprod
  rw [Complex.norm_real, Real.norm_eq_abs] at hb'
  simpa only [mixedMoment, Fin.prod_const] using (le_abs_self _).trans hb'

/-- The second-order estimate need hold only on the tail. The Hermite
realization is applied there and its subsequence is indexed back into a. -/
private theorem compact_of_growth (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : IsMesh a) (hg : WeightedCorrelationGrowth ν p a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧ IsProbeTangent ν p (a ∘ k) μ := by
  obtain ⟨s, D, _, _, h⟩ := hg
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h 2 (by decide))
  obtain ⟨q, hq, hdecay⟩ := exists_decay_seminorm s
  let laws := fun j => probeFieldLaw ν p (a (j + J))
  let B := D ^ 2 * Real.sqrt ((2 : ℕ).factorial : ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hr := cutoffRealizationOfHermiteCovariance laws q hq B hB
    (fun j f => integrable_probeFieldLaw_of_continuous ν.val p (ha.1 (j + J))
      ((continuous_eval_const f).pow 2))
    (fun j => variance_bound ν p (ha.1 (j + J)) s B (hJ _ (Nat.le_add_left _ _)) q hdecay)
  obtain ⟨k, μ, hk, hμ⟩ := hr.some.exists_tendsto_subseq
  exact ⟨fun j => k j + J, μ, hk.add_const J,
    ⟨fun j => ha.1 (k j + J), ha.2.comp (hk.add_const J).tendsto_atTop⟩, hμ⟩

/-- Once the normalization is positive the probe has exactly unit second
moment, and the free-boundary spin flip centers every evaluation. -/
private theorem normalized_at_mesh (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) (hp : 0 < normalization ν p a) :
    IsVarianceNormalized p (probeFieldLaw ν p a) := by
  refine ⟨probeFieldLaw_centered ν p ha,
    integrable_probeFieldLaw_of_continuous ν.val p ha ((continuous_eval_const p.test).pow 2), ?_⟩
  exact Real.sqrt_eq_one.mp ((probeFieldLaw_sqrt_secondMoment ν p p ha).trans (div_self hp.ne'))

end Compactness

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (WeightedCorrelationGrowth IsProbeTangent)

/-- For each test the normalizing factor is positive on the whole tail of
the original sequence of real meshes. -/
theorem eventually_normalization_pos (ν : CriticalState) (p : NormalizationTest)
    {a : ℕ → ℝ} (ha : IsVanishingMesh a) :
    ∀ᶠ j in atTop, 0 < normalization ν p (a j) := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := exists_mesh_comparison ν p ha
  exact h.mono fun _ hj => hj.2.1

/-- The factorial bound is valid at every order on arbitrary vanishing meshes. -/
theorem weighted_growth (ν : CriticalState) (p : NormalizationTest)
    {a : ℕ → ℝ} (ha : IsVanishingMesh a) :
    WeightedCorrelationGrowth ν (asProbe p) a := by
  obtain ⟨N, δ, C, hN, hδ, hδ', hC, h⟩ := exists_mesh_comparison ν p ha
  exact growth_of_comparison ν (asProbe p) ha.1 N hN hδ hδ' hC
    (h.mono fun _ hj => ⟨hj.1, hj.2.2⟩)

/-- Relative compactness holds for every prescribed variance normalization
and every positive sequence tending to zero. -/
theorem exists_weakly_convergent_subsequence (ν : CriticalState) (p : NormalizationTest)
    (a : ℕ → ℝ) (ha : IsVanishingMesh a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧ IsSubsequentialScalingLimit ν p (a ∘ k) μ :=
  compact_of_growth ν (asProbe p) ha (weighted_growth ν p ha)

/-- Weak convergence on the specified sequence gives convergence of all
mixed moments on that sequence, including integrability at every cutoff. -/
theorem mixed_moments_converge (ν : CriticalState) (p : NormalizationTest)
    (a : ℕ → ℝ) (μ : FieldLaw) (ht : IsSubsequentialScalingLimit ν p a μ) :
    MixedMomentsConverge ν p a μ ∧ IsVarianceNormalized p μ := by
  have ht' : IsProbeTangent ν (asProbe p) a μ := ht
  have hm := ht'.probeMomentsConverge ((weighted_growth ν p ht.1).uniformProbeMomentBounds ht.1.1)
  refine ⟨hm, hm.isVarianceNormalized ?_⟩
  exact (eventually_normalization_pos ν p ht.1).mono fun j hj =>
    normalized_at_mesh ν (asProbe p) (ht.1.1 j) hj

section ChangeTest

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- On the original sequence every other probe has a limiting relative scale. -/
theorem tendsto_normalization_ratio (ht : IsSubsequentialScalingLimit ν p a μ)
    (q : NormalizationTest) :
    Tendsto (fun j => normalization ν q (a j) / normalization ν p (a j)) atTop
      (𝓝 (Real.sqrt (∫ ω : TemperedField, (ω q.test) ^ 2 ∂μ.toMeasure))) := by
  have h := ((mixed_moments_converge ν p a μ ht).1 2 (fun _ => q.test)).2.2
  have h₂ : Tendsto
      (fun j => ∫ ω : TemperedField, (ω q.test) ^ 2 ∂(normalizedFieldLaw ν p (a j)).toMeasure)
      atTop (𝓝 (∫ ω : TemperedField, (ω q.test) ^ 2 ∂μ.toMeasure)) := by
    simpa only [mixedMoment, Fin.prod_const] using h
  exact h₂.sqrt.congr fun j =>
    ConstructiveQFT.Model.Ising3D.ScalingLimit.probeFieldLaw_sqrt_secondMoment ν
      (asProbe p) (asProbe q) (ht.1.1 j)

/-- The limiting scale is strictly positive. Compactness in the second
normalization supplies a subsequential limit for its reciprocal. Their
product is eventually one on that subsequence. -/
theorem variance_pos (ht : IsSubsequentialScalingLimit ν p a μ) (q : NormalizationTest) :
    0 < ∫ ω : TemperedField, (ω q.test) ^ 2 ∂μ.toMeasure := by
  obtain ⟨k, η, hk, hη⟩ := exists_weakly_convergent_subsequence ν q a ht.1
  have h := ((tendsto_normalization_ratio ht q).comp hk.tendsto_atTop).mul
    (tendsto_normalization_ratio hη p)
  have he := tendsto_nhds_unique_of_eventuallyEq h (tendsto_const_nhds (x := (1 : ℝ))) (by
    filter_upwards [eventually_normalization_pos ν p hη.1,
      eventually_normalization_pos ν q hη.1] with j hp hq
    simp only [Function.comp_apply] at hp hq ⊢
    field_simp)
  exact Real.sqrt_pos.mp ((Real.sqrt_nonneg _).lt_of_ne
    (left_ne_zero_of_mul (he.trans_ne one_ne_zero)).symm)

/-- A different normalization therefore converges along the very same
sequence, to the law rescaled by a single positive factor. -/
theorem change_test (ht : IsSubsequentialScalingLimit ν p a μ) (q : NormalizationTest) :
    ∃ c : ℝ, 0 < c ∧ IsSubsequentialScalingLimit ν q a (μ.map (fun ω => c • ω)) := by
  have hp := variance_pos ht q
  have ht' : IsProbeTangent ν (asProbe p) a μ := ht
  exact ⟨_, inv_pos.mpr (Real.sqrt_pos.mpr hp),
    ht'.changeProbe_of_pos (ν := ν) (mixed_moments_converge ν p a μ ht).1 (asProbe q) hp⟩

end ChangeTest

end IsingI
end
