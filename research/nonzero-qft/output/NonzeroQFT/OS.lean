module

public import NonzeroQFT.OSAnalysis
public import NonzeroQFT.OSClusterTensor
public import NonzeroQFT.OSCutoffProduct
public import NonzeroQFT.OSCutoffSymmetry
public import NonzeroQFT.OSPositivity
public import NonzeroQFT.OSReality
public import NonzeroQFT.OSTensorPower

/-! Reconstruction of the scalar OS family from estimates on joint lattice moments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped BigOperators Topology

/-- Distributional clustering on full joint test functions under large spatial translations.
This is equation (5.6) of the manuscript `clustering.md`, restricted to spatial translations. -/
def FullTestClustering (M : MomentDistribution) : Prop :=
  ∀ n m (f : Test 2 n) (g : Test 2 m) (ε : ℝ), 0 < ε →
    ∃ R > (0 : ℝ), ∀ a : Point 2, a 0 = 0 → R ^ 2 < ∑ i : Fin 2, a (Fin.succ i) ^ 2 →
      ∀ h : Test 2 (n + m),
        (∀ x, h x = f (fun i => x (Fin.castAdd m i)) * g (fun j => x (Fin.natAdd n j) - a)) →
          ‖M (n + m) h - M n f * M m g‖ < ε

/-- Clustering on the compactly supported joint tests used by axiom E4. -/
def CompactTestClustering (M : MomentDistribution) : Prop :=
  ∀ n m (f : Test 2 n) (g : Test 2 m),
    HasCompactSupport (f : Config 2 n → ℂ) → HasCompactSupport (g : Config 2 m → ℂ) →
    ∀ ε : ℝ, 0 < ε → ∃ R > (0 : ℝ), ∀ v : Point 2, v 0 = 0 →
      R ^ 2 < ∑ i : Fin 2, v (Fin.succ i) ^ 2 → ∀ h : Test 2 (n + m),
        (∀ x, h x = f (fun i => x (Fin.castAdd m i)) * g (fun j => x (Fin.natAdd n j) - v)) →
          ‖M (n + m) h - M n f * M m g‖ < ε

theorem FullTestClustering.compactTestClustering {M : MomentDistribution} (h : FullTestClustering M) :
    CompactTestClustering M :=
  fun n m f g _ _ => h n m f g

/-- The analytic inputs to reconstruction on one mesh sequence. The test spaces in
joint convergence, Euclidean defects, growth and clustering include collision diagonals. -/
def CutoffOSInput (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) : Prop :=
  ∃ M : MomentDistribution, CutoffJointConvergence ν p a M ∧ VanishingEuclideanDefect ν p a ∧
    (∀ᶠ j in atTop, OSReflectionPositive (fun n f => cutoffJointMoment ν p (a j) n f.val)) ∧
    FullTestClustering M ∧ FullTestGrowth M

/-- A limit on joint tests represents the ordinary sequential limits of the field moments
whenever its filter refines the tail filter of the same mesh sequence. -/
theorem CutoffJointConvergenceAlong.representsFieldMoments
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν p a M l) (hle : l ≤ atTop)
    (hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j))
    (hm : ProbeMomentsConverge ν p a μ) :
    RepresentsFieldMoments μ M := by
  intro n f
  obtain ⟨t, ht⟩ := exists_realTensor n f
  refine ⟨(hm n f).1, t, ht, tendsto_nhds_unique (hc n t) ?_⟩
  apply (((Complex.continuous_ofReal.tendsto _).comp (hm n f).2.2).mono_left hle).congr'
  filter_upwards [hmag.filter_mono hle] with j hj
  exact (cutoffJointMoment_eq_mixedMoment ν p hj f t ht).symm

/-- The sequential version of the product identification. -/
theorem CutoffJointConvergence.representsFieldMoments
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} {M : MomentDistribution}
    (hc : CutoffJointConvergence ν p a M)
    (hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j))
    (hm : ProbeMomentsConverge ν p a μ) :
    RepresentsFieldMoments μ M :=
  CutoffJointConvergenceAlong.representsFieldMoments hc le_rfl hmag hm

/-- An auxiliary filter provides joint moments while the limiting field law and all its
real mixed moments retain their ordinary sequential convergence. -/
theorem hasOSMoments_of_joint_properties
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν p a M l)
    (hM : RepresentsFieldMoments μ M) (hi : IsEuclideanInvariant M)
    (hp : ∀ᶠ j in l, OSReflectionPositive (fun n f => cutoffJointMoment ν p (a j) n f.val))
    (hcl : CompactTestClustering M) (hgrowth : FullTestGrowth M) : HasOSMoments μ := by
  let S : OsterwalderSchraderFamily 2 := {
    S := restrictToZeroTests M
    normalized := fun f => hM.zero_point f.val
    E0_tempered := restrictToZeroTests_continuous M
    E0_linear := restrictToZeroTests_linear M
    E0_reality := os_reality_of_conjugation hi (by
      intro n f
      apply tendsto_nhds_unique ((Complex.conjCLE.continuous.tendsto (M n f)).comp (hc n f))
      exact (hc n (conjugateTest n f)).congr fun j =>
        (cutoffJointMoment_conj ν p (a j) n f (conjugateTest n f) (fun _ => rfl)).symm)
    E1_translation_invariant := by
      intro n a f g hfg
      apply (hi n 1 a (by simp) f.val g.val ?_).symm
      simpa using hfg
    E1_rotation_invariant := by
      intro n Q hQ _ f g hfg
      apply (hi n Q 0 hQ f.val g.val ?_).symm
      simpa using hfg
    E2_reflection_positive :=
      osReflectionPositive_of_tendsto (fun n f => hc n f.val) hp
    E3_symmetric := by
      intro n σ f g hfg
      apply tendsto_nhds_unique (hc n f.val)
      exact (hc n g.val).congr fun j => (cutoffJointMoment_permutation ν p (a j) n σ f.val g.val hfg).symm
    E4_cluster := by
      intro n m f g hf hg ε hε
      obtain ⟨R, hR, hsmall⟩ := hcl n m f.val g.val hf hg ε hε
      obtain ⟨T, hT, hseparate⟩ := NonzeroQFT.exists_separated_cluster_tensor f g hf hg
      refine ⟨max R T, lt_of_lt_of_le hR (le_max_left _ _), fun a ha hlarge => ?_⟩
      obtain ⟨t, ht⟩ := hseparate a
        ((pow_le_pow_left₀ hT.le (le_max_right R T) 2).trans_lt hlarge)
      exact ⟨t, ht, hsmall a ha ((pow_le_pow_left₀ hR.le (le_max_left R T) 2).trans_lt hlarge)
        t.val ht⟩ }
  exact ⟨M, S, hM, hi, fun _ _ => rfl, hgrowth.linearGrowth⟩

/-- A vanishing Euclidean defect supplies the joint invariance used in reconstruction. -/
theorem hasOSMoments_of_compact_joint_filter
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν p a M l) (hle : l ≤ atTop)
    (hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j))
    (hm : ProbeMomentsConverge ν p a μ)
    (hd : VanishingEuclideanDefect ν p a)
    (hp : ∀ᶠ j in l, OSReflectionPositive (fun n f => cutoffJointMoment ν p (a j) n f.val))
    (hcl : CompactTestClustering M) (hgrowth : FullTestGrowth M) : HasOSMoments μ := by
  have hi : IsEuclideanInvariant M := by
    intro n Q v hQ f g hfg
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hc n g).sub (hc n f))
      ((hd n Q v hQ f g hfg).mono_left hle))
  exact hasOSMoments_of_joint_properties hc (hc.representsFieldMoments hle hmag hm) hi hp hcl hgrowth

/-- Reconstruction when clustering holds on all joint Schwartz tests. -/
theorem hasOSMoments_of_joint_filter
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν p a M l) (hle : l ≤ atTop)
    (hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j))
    (hm : ProbeMomentsConverge ν p a μ)
    (hd : VanishingEuclideanDefect ν p a)
    (hp : ∀ᶠ j in l, OSReflectionPositive (fun n f => cutoffJointMoment ν p (a j) n f.val))
    (hcl : FullTestClustering M) (hgrowth : FullTestGrowth M) : HasOSMoments μ :=
  hasOSMoments_of_compact_joint_filter hc hle hmag hm hd hp hcl.compactTestClustering hgrowth

/-- Reconstruction from an ordinary sequential limit on joint tests. -/
theorem hasOSMoments_of_cutoff_input
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw}
    (hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j))
    (h : CutoffOSInput ν p a) (hm : ProbeMomentsConverge ν p a μ) : HasOSMoments μ := by
  obtain ⟨M, hc, hd, hp, hcl, hg⟩ := h
  exact hasOSMoments_of_joint_filter (M := M) hc le_rfl hmag hm hd hp hcl hg

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
