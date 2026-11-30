module

public import NonzeroQFT.AngularDensity
public import NonzeroQFT.JointMeasureBound
public import NonzeroQFT.JointMeasureRadonNikodym
public import NonzeroQFT.SeparatedCoefficient

/-! Measurable joint moment densities away from coincident Ising insertions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-- On each bounded, uniformly separated region the joint moment measure is bounded
above by a constant multiple of Lebesgue measure. -/
theorem CutoffJointConvergenceAlong.measure_le_on_separated_region {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹))
    {n : ℕ} {ρ : Measure (Config 2 n)} (hρ : RepresentsJointMeasure M n ρ)
    (R : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ρ.restrict (separatedConfigRegion n R δ) ≤
      (C : ℝ≥0∞) • (volume : Measure (Config 2 n)).restrict (separatedConfigRegion n R δ) := by
  obtain ⟨C, hC, hbound⟩ := ν.separated_coefficient_bound n ((R : ℝ) + 1) δ (by positivity) hδ
  refine ⟨⟨C, hC⟩, hc.restrict_measure_le_of_cellBound hle ha hρ
    (isOpen_separatedConfigRegion n R δ) _ (Eventually.of_forall fun j z hz => ?_)⟩
  have hN : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ha.1 j))
  apply hbound (N j) hN z
  · intro i
    apply (norm_le_pi_norm (fun i => latticePoint (N j : ℝ)⁻¹ (z i)) i).trans
    have hr := hz.1
    linarith
  · exact fun i k hik => (hz.2 i k hik).le

/-- Measurable nonnegative correlation densities represent all compact, separated joint tests.
The density is essentially bounded in every bounded uniformly separated region. -/
def HasMeasurableSeparatedDensity (M : MomentDistribution) (K : CorrelationKernel) : Prop :=
  ∀ n, Measurable (K n) ∧ (∀ x, 0 ≤ K n x) ∧
    (∀ (R : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ≥0,
      ∀ᵐ x ∂(volume : Measure (Config 2 n)).restrict (separatedConfigRegion n R δ), K n x ≤ C) ∧
    ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
      Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) →
        Integrable (fun x => (K n x : ℂ) * f x) volume ∧ M n f = ∫ x, (K n x : ℂ) * f x

/-- All arities of a common critical Ising joint limit admit separated densities.
The proof uses positivity, the finite-box Wick bound, and lattice Riemann sums. -/
theorem CutoffJointConvergenceAlong.exists_measurableSeparatedDensity {ν : CriticalState}
    {N : ℕ → ℕ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l)
    (hle : l ≤ atTop) (ha : IsMesh (fun j => (N j : ℝ)⁻¹)) :
    ∃ K : CorrelationKernel, HasMeasurableSeparatedDensity M K := by
  choose ρ hρ using hc.exists_jointMeasure ha.1
  refine ⟨fun n => separatedJointDensity (ρ n), fun n => ?_⟩
  let : (ρ n).Regular := (hρ n).1
  have hdom := hc.measure_le_on_separated_region hle ha (hρ n)
  refine ⟨measurable_separatedJointDensity _, separatedJointDensity_nonneg _, ?_, ?_⟩
  · intro R δ hδ
    obtain ⟨C, hC⟩ := hdom R δ hδ
    exact ⟨C, ae_separatedJointDensity_le_of_restrict_le (isOpen_separatedConfigRegion ..).measurableSet C hC⟩
  · intro f hf hdis
    obtain ⟨hi, hr⟩ := (hρ n).2 f hf
    obtain ⟨hiK, hK⟩ := integral_separatedJointDensity
      (absolutelyContinuous_injective_of_separated_le (ρ n) hdom) f hi hdis
    exact ⟨hiK, hr.trans hK⟩

/-- Replacing an almost-everywhere density by a representative continuous away from
collisions supplies the pointwise kernel used in the angular argument. -/
theorem HasMeasurableSeparatedDensity.of_continuousRepresentative
    {M : MomentDistribution} {K H : CorrelationKernel} (h : HasMeasurableSeparatedDensity M K)
    (hrep : ∀ n, 0 < n → Even n →
      ContinuousOn (H n) {x | Function.Injective x} ∧
      H n =ᵐ[(volume : Measure (Config 2 n)).restrict {x | Function.Injective x}] K n) :
    HasSeparatedMomentDensity M H := by
  intro n hn he
  obtain ⟨hcont, hae⟩ := hrep n hn he
  refine ⟨hcont, fun f hf hd => ?_⟩
  obtain ⟨hi, hM⟩ := (h n).2.2.2 f hf hd
  have heq : (fun x => (H n x : ℂ) * f x) =ᵐ[volume] fun x => (K n x : ℂ) * f x := by
    have hsep := (ae_restrict_iff' (isOpen_setOf_injective_config 2 n).measurableSet).mp hae
    filter_upwards [hsep, ae_injective_config n] with x hh hx
    rw [hh hx]
  exact ⟨hi.congr heq.symm, hM.trans (integral_congr_ae heq.symm)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
