module

public import NonzeroQFT.Euclidean
public import NonzeroQFT.EuclideanCompactDensity
public import NonzeroQFT.EuclideanPullback
public import NonzeroQFT.EuclideanDominatedTest
public import NonzeroQFT.OSClusterApprox
public import NonzeroQFT.OSCutoffProduct
public import NonzeroQFT.Magnetization
import NonzeroQFT.OSTensorPower

/-! Proper rotations need only be tested on fixed products of real smeared fields.
Weighted correlation bounds extend the estimate to complex joint tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology

/-- The proper-rotation defect in mixed moments of compact real probes, on the chosen
cutoff sequence. This is the product-test form of the axial rotation audit. -/
def VanishingProductRotationDefect (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℕ → ℝ) : Prop :=
  ∀ n (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1), Q.det = 1 →
    ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) →
    Tendsto (fun j => mixedMoment (probeFieldLaw ν p (a j)) (fun i => rotationRealTestCLM Q hQ (f i)) -
      mixedMoment (probeFieldLaw ν p (a j)) f) atTop (𝓝 0)

/-- Pure rotation invariance on products for an individual limiting field law. -/
def ProperRotationMoments (μ : FieldLaw) : Prop :=
  ∀ n (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1), Q.det = 1 →
    ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) →
    mixedMoment μ (fun i => rotationRealTestCLM Q hQ (f i)) = mixedMoment μ f

theorem ProperRotationMoments.vanishingProductRotationDefect {μ : FieldLaw}
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {a : ℕ → ℝ}
    (hμ : ProperRotationMoments μ) (hc : ProbeMomentsConverge ν p a μ) :
    VanishingProductRotationDefect ν p a := by
  intro n Q hQ hd f hf
  simpa only [hμ n Q hQ hd f hf, sub_self] using
    ((hc n (fun i => rotationRealTestCLM Q hQ (f i))).2.2.sub (hc n f).2.2)

theorem VanishingProductRotationDefect.subsequence {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {k : ℕ → ℕ}
    (h : VanishingProductRotationDefect ν p a) (hk : StrictMono k) :
    VanishingProductRotationDefect ν p (a ∘ k) :=
  fun n Q hQ hd f hf => (h n Q hQ hd f hf).comp hk.tendsto_atTop

private theorem rotation_defect_span {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (h : VanishingProductRotationDefect ν p a) {n : ℕ}
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1)
    {F : Test 2 n} (hF : F ∈ RealTensorSpan n) :
    Tendsto (fun j => cutoffJointMoment ν p (a j) n (rotationTestCLM Q hQ F) -
      cutoffJointMoment ν p (a j) n F) atTop (𝓝 0) := by
  let N j := cutoffJointMomentLinear ν p (ha j) n
  let D j : Test 2 n →ₗ[ℂ] ℂ := (N j).comp (rotationTestCLM Q hQ).toLinearMap - N j
  change Tendsto (fun j => D j F) atTop (𝓝 0)
  induction hF using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨f, hf, ht⟩ := ht
    have hrot : IsRealTensor (fun i => rotationRealTestCLM Q hQ (f i)) (rotationTestCLM Q hQ t) :=
      fun x => ht (fun i => Q.mulVec (x i))
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp (h n Q hQ hd f hf)
    simpa only [D, LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, N,
      cutoffJointMomentLinear, LinearMap.coe_mk, AddHom.coe_mk,
      cutoffJointMoment_eq_mixedMoment ν p (isMagnetizationAtMesh (ha _)) _ _ hrot,
      cutoffJointMoment_eq_mixedMoment ν p (isMagnetizationAtMesh (ha _)) _ _ ht,
      Function.comp_def, Complex.ofReal_sub, Complex.ofReal_zero] using hc
  | zero => simpa only [map_zero] using (tendsto_const_nhds (x := (0 : ℂ)))
  | add t u _ _ ht hu => simpa only [map_add, add_zero] using ht.add hu
  | smul c t _ ht => simpa only [map_smul, smul_zero] using ht.const_smul c

private theorem tendsto_zero_of_approx_bound {u : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (H : ∀ δ > 0, ∃ v : ℕ → ℂ, Tendsto v atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ‖u j - v j‖ ≤ δ * C) : Tendsto u atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hC' : 0 < C + 1 := by positivity
  let δ := (ε / 2) / (C + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) hC'
  have hbound : δ * C ≤ ε / 2 := calc
    δ * C ≤ δ * (C + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    _ = ε / 2 := div_mul_cancel₀ _ hC'.ne'
  obtain ⟨v, hv, hclose⟩ := H δ hδ
  filter_upwards [hclose, NormedAddGroup.tendsto_nhds_zero.mp hv (ε / 2) (half_pos hε)]
    with j hj hjv
  calc
    ‖u j‖ = ‖(u j - v j) + v j‖ := by rw [sub_add_cancel]
    _ ≤ ‖u j - v j‖ + ‖v j‖ := norm_add_le _ _
    _ < ε := by linarith

/-- Compact joint tests inherit the proper-rotation defect bound from their weighted
uniform approximations by real tensor products. -/
theorem VanishingProductRotationDefect.compact {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (h : VanishingProductRotationDefect ν p a)
    (ha : ∀ j, 0 < a j) (hw : WeightedCorrelationGrowth ν p a) {n : ℕ}
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1)
    (F : Test 2 n) (hF : HasCompactSupport (F : Config 2 n → ℂ)) :
    Tendsto (fun j => cutoffJointMoment ν p (a j) n (rotationTestCLM Q hQ F) -
      cutoffJointMoment ν p (a j) n F) atTop (𝓝 0) := by
  by_cases hn : n = 0
  · subst n
    have hRF : rotationTestCLM Q hQ F = F :=
      SchwartzMap.ext fun x => congrArg F (Subsingleton.elim _ _)
    simp [hRF]
  obtain ⟨ψ, _, hψ, _, happ⟩ := exists_realTensorSpan_approx F hF
  obtain ⟨T, hT⟩ := exists_realTensor n (fun _ => ψ)
  have hTnorm (x : Config 2 n) : ‖T x‖ = ∏ i, ψ (x i) := by
    rw [hT, Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hψ _)]
  let R := rotationTestCLM (n := n) Q hQ
  obtain ⟨B, hB, hb⟩ := hw.exists_eventually_norm_cutoffJointMoment_le_of_domination ha
    (Nat.pos_of_ne_zero hn) T
  obtain ⟨C, hC, hc⟩ := hw.exists_eventually_norm_cutoffJointMoment_le_of_domination ha
    (Nat.pos_of_ne_zero hn) (R T)
  apply tendsto_zero_of_approx_bound (add_nonneg hC hB)
  intro δ hδ
  obtain ⟨P, hP, herr⟩ := happ δ hδ
  refine ⟨_, rotation_defect_span ha h Q hQ hd hP, ?_⟩
  filter_upwards [hb, hc] with j hj hjR
  have he (x : Config 2 n) : ‖(F - P) x‖ ≤ δ * ‖T x‖ := by
    rw [hTnorm]; exact herr x
  have hrot (x : Config 2 n) : ‖(R (F - P)) x‖ ≤ δ * ‖(R T) x‖ :=
    he (fun i => Q.mulVec (x i))
  let L := cutoffJointMomentLinear ν p (ha j) n
  change ‖(L (R F) - L F) - (L (R P) - L P)‖ ≤ δ * (C + B)
  calc
    _ = ‖L (R (F - P)) - L (F - P)‖ := by simp only [map_sub]; abel_nf
    _ ≤ ‖L (R (F - P))‖ + ‖L (F - P)‖ := norm_sub_le _ _
    _ ≤ δ * C + δ * B := add_le_add (hjR _ δ hδ.le hrot) (hj _ δ hδ.le he)
    _ = _ := (mul_add ..).symm

/-- Fixed compact real product probes determine the rotation defect on the full complex
Schwartz spaces. No tensor-density assumption is needed. -/
theorem vanishingRotationDefect_of_products {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hw : WeightedCorrelationGrowth ν p a) (h : VanishingProductRotationDefect ν p a) :
    VanishingRotationDefect ν p a := by
  intro n Q hQ hd F G hFG
  have heq : G = rotationTestCLM Q hQ F := SchwartzMap.ext hFG
  rw [heq]
  exact hw.tendsto_cutoff_defect_of_compact ha (rotationTestCLM Q hQ) (h.compact ha hw Q hQ hd) F

/-- For critical Ising cutoffs it suffices to verify proper rotations on mixed moments
of compactly supported real probes. -/
theorem euclideanDefect_of_product_rotations (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (h : VanishingProductRotationDefect ν p a) : VanishingEuclideanDefect ν p a :=
  euclideanDefect_of_rotation ν p ha hw (vanishingRotationDefect_of_products ha.1 hw h)

/-- The moment distributions on any common refining filter inherit Euclidean covariance
from pure rotations of the real smeared moments of the selected limiting law. -/
theorem ProperRotationMoments.euclideanInvariant {μ : FieldLaw}
    (hμ : ProperRotationMoments μ) (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) {l : Filter ℕ} [l.NeBot] (hle : l ≤ atTop)
    {M : MomentDistribution} (hc : CutoffJointConvergenceAlong ν p a M l) :
    IsEuclideanInvariant M := by
  have hd := euclideanDefect_of_product_rotations ν p ha hw (hμ.vanishingProductRotationDefect hm)
  intro n Q v hQ f g hfg
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hc n g).sub (hc n f))
    ((hd n Q v hQ f g hfg).mono_left hle))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
