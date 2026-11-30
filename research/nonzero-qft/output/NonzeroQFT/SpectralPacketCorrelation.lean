module

public import NonzeroQFT.HankelPacket
public import NonzeroQFT.OSSymmetry

import NonzeroQFT.EuclideanTranslationTest
import NonzeroQFT.OS
import NonzeroQFT.OSWeightedLimit

/-! Ordinary spatial correlations of finitely many polynomial observables. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom

/-- The correlation of two labeled polynomial observables, conjugate-linear in
the left observable, with the right observable translated by `x`. -/
def spectralPacketCorrelation (μ : FieldLaw) {G : Type*} {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (F : G → (i : Fin k) → Fin (n i) → RealTest)
    (x : Point 2) (g h : G) : ℂ :=
  mirrorPolynomialPair μ c (fun i j => shiftProbe x (F h i j)) (F g)

private theorem continuous_mixedMoment_append_shift {μ : FieldLaw} {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) {r s : ℕ} (g : Fin r → RealTest) (f : Fin s → RealTest) :
    Continuous (fun x : Point 2 =>
      (mixedMoment μ (Fin.append g (fun j => shiftProbe x (f j))) : ℂ)) := by
  obtain ⟨_, T, hT, _⟩ := hM (r + s) (Fin.append g f)
  let u (x : Point 2) : Config 2 (r + s) := Fin.append (fun _ : Fin r => 0) (fun _ : Fin s => x)
  have hu : Continuous u := by
    apply continuous_pi
    intro l
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · simpa only [u, Fin.append_left] using
        (continuous_const : Continuous (fun _ : Point 2 => (0 : Point 2)))
    · simp only [u, Fin.append_right]
      exact continuous_id
  have htensor (x : Point 2) :
      IsRealTensor (Fin.append g (fun j => shiftProbe x (f j))) (T.compSubConstCLM ℝ (u x)) := by
    intro z
    rw [SchwartzMap.compSubConstCLM_apply, hT]
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.sub_apply, u,
      sub_zero, shiftProbe_apply]
  exact ((M (r + s)).continuous.comp ((continuous_schwartz_shift T).comp hu)).congr
    (fun x => hM.apply_realTensor (htensor x))

/-- A joint distribution representing the mixed moments makes the packet correlation
continuous in the full spatial displacement. -/
theorem continuous_spectralPacketCorrelation {μ : FieldLaw} {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) {G : Type*} {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (F : G → (i : Fin k) → Fin (n i) → RealTest) (g h : G) :
    Continuous (fun x => spectralPacketCorrelation μ c F x g h) := by
  have hI (l : ℕ) (f : Fin l → RealTest) := (hM l f).1
  simp only [spectralPacketCorrelation, mirrorPolynomialPair_eq_sum μ hI]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_mixedMoment_append_shift hM (F g i) (F h j))

/-- The packet correlation is jointly continuous in the displacement and both discrete labels. -/
theorem continuous_spectralPacketCorrelation_joint {μ : FieldLaw} {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (F : G → (i : Fin k) → Fin (n i) → RealTest) :
    Continuous (fun q : Point 2 × G × G => spectralPacketCorrelation μ c F q.1 q.2.1 q.2.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  exact continuousAt_prod_of_discrete_right.mpr
    (continuous_spectralPacketCorrelation hM c F q.2.1 q.2.2).continuousAt

private theorem norm_mixedMoment_append_le (μ : FieldLaw)
    (hI : ∀ (r : ℕ) (f : Fin r → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure)
    {r s : ℕ} (g : Fin r → RealTest) (f : Fin s → RealTest) :
    ‖mixedMoment μ (Fin.append g f)‖ ≤
      mixedMoment μ (Fin.append g g) + mixedMoment μ (Fin.append f f) := by
  unfold mixedMoment
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add (hI _ (Fin.append g g)) (hI _ (Fin.append f f))]
  apply integral_mono (hI _ (Fin.append g f)).norm
    ((hI _ (Fin.append g g)).add (hI _ (Fin.append f f)))
  intro ω
  simp only [Pi.add_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Real.norm_eq_abs, abs_mul]
  generalize (∏ i, ω (g i)) = x, (∏ i, ω (f i)) = y
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y, sq_nonneg x, sq_nonneg y]

/-- Stationary mixed moments give a common bound over all displacements and pairs of
observables in a finite family. -/
theorem exists_bound_spectralPacketCorrelation {μ : FieldLaw}
    (hT : TranslationInvariantMoments μ)
    (hI : ∀ (r : ℕ) (f : Fin r → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure)
    {G : Type*} [Finite G] {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (F : G → (i : Fin k) → Fin (n i) → RealTest) :
    ∃ B : ℝ, ∀ (x : Point 2) (g h : G), ‖spectralPacketCorrelation μ c F x g h‖ ≤ B := by
  classical
  let _ := Fintype.ofFinite G
  let bound (q : G × G) : ℝ := ∑ i, ∑ j, ‖star (c i) * c j‖ *
    (mixedMoment μ (Fin.append (F q.1 i) (F q.1 i)) +
      mixedMoment μ (Fin.append (F q.2 j) (F q.2 j)))
  have hbound (x : Point 2) (g h : G) : ‖spectralPacketCorrelation μ c F x g h‖ ≤ bound (g, h) := by
    let shifted (j : Fin k) (l : Fin (n j)) := shiftProbe x (F h j l)
    have hshift (j : Fin k) : mixedMoment μ (Fin.append (shifted j) (shifted j)) =
        mixedMoment μ (Fin.append (F h j) (F h j)) := by
      rw [← hT _ (Fin.append (F h j) (F h j)) x]
      congr 1
      funext l
      refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;>
        simp only [shifted, Fin.append_left, Fin.append_right]
    change ‖mirrorPolynomialPair μ c shifted (F g)‖ ≤ bound (g, h)
    rw [mirrorPolynomialPair_eq_sum μ hI]
    refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul, Complex.norm_real]
    have hij := norm_mixedMoment_append_le μ hI (F g i) (shifted j)
    rw [hshift j] at hij
    exact mul_le_mul_of_nonneg_left hij (norm_nonneg _)
  refine ⟨∑ q, bound q, fun x g h => (hbound x g h).trans ?_⟩
  exact Finset.single_le_sum (fun q _ => (norm_nonneg _).trans (hbound 0 q.1 q.2))
    (Finset.mem_univ (g, h))

private theorem exists_representsFieldMoments_of_tangent {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ) :
    ∃ M : MomentDistribution, RepresentsFieldMoments μ M := by
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ha.1 hw
  let : l.NeBot := hl
  have hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j) :=
    Eventually.of_forall fun j => isMagnetizationAtMesh (ha.1 j)
  exact ⟨M, CutoffJointConvergenceAlong.representsFieldMoments hc hle hmag hm⟩

/-- The tangent correlation is continuous in its full spatial displacement. -/
theorem continuous_spectralPacketCorrelation_of_tangent {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    {G : Type*} {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (F : G → (i : Fin k) → Fin (n i) → RealTest) (g h : G) :
    Continuous (fun x => spectralPacketCorrelation μ c F x g h) := by
  obtain ⟨M, hM⟩ := exists_representsFieldMoments_of_tangent ha hw hm
  exact continuous_spectralPacketCorrelation hM c F g h

/-- The tangent correlation is jointly continuous in displacement and both discrete labels. -/
theorem continuous_spectralPacketCorrelation_joint_of_tangent
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {a : ℕ → ℝ}
    {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) {G : Type*} [TopologicalSpace G] [DiscreteTopology G]
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (F : G → (i : Fin k) → Fin (n i) → RealTest) :
    Continuous (fun q : Point 2 × G × G => spectralPacketCorrelation μ c F q.1 q.2.1 q.2.2) := by
  obtain ⟨M, hM⟩ := exists_representsFieldMoments_of_tangent ha hw hm
  exact continuous_spectralPacketCorrelation_joint hM c F

/-- The critical tangent has a uniform correlation bound over every finite family. -/
theorem exists_bound_spectralPacketCorrelation_of_tangent (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    {G : Type*} [Finite G] {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (F : G → (i : Fin k) → Fin (n i) → RealTest) :
    ∃ B : ℝ, ∀ (x : Point 2) (g h : G), ‖spectralPacketCorrelation μ c F x g h‖ ≤ B :=
  exists_bound_spectralPacketCorrelation (translationInvariantMoments_of_tangent ν p ha hw hm)
    (fun r f => (hm r f).1) c F

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
