module

public import NonzeroQFT.OSGrowth
public import NonzeroQFT.OSJointConvergence

/-! A joint distribution limit of the weighted cutoff correlations along one ultrafilter. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped Topology

private theorem hasSum_cutoffJointMoment_of_pos (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a) {n : ℕ} (f : Test 2 n) :
    HasSum (fun z : Fin n → Site => (cutoffSpinCorrelation ν p a z : ℂ) *
      f (fun i => latticePoint a (z i))) (cutoffJointMoment ν p a n f) :=
  hasSum_cutoffSpinCorrelation ν p a f (summable_norm_joint_latticePoint ha n f)

/-- At a positive mesh the absolutely convergent joint cutoff moment is complex-linear. -/
def cutoffJointMomentLinear (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a) (n : ℕ) : Test 2 n →ₗ[ℂ] ℂ where
  toFun := cutoffJointMoment ν p a n
  map_add' f g := by
    apply (hasSum_cutoffJointMoment_of_pos ν p ha (f + g)).unique
    simpa only [add_apply, mul_add] using
      (hasSum_cutoffJointMoment_of_pos ν p ha f).add
        (hasSum_cutoffJointMoment_of_pos ν p ha g)
  map_smul' c f := by
    apply (hasSum_cutoffJointMoment_of_pos ν p ha (c • f)).unique
    simpa only [smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm] using
      (hasSum_cutoffJointMoment_of_pos ν p ha f).mul_left c

private theorem weightedCorrelationGrowth_including_zero {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (hw : WeightedCorrelationGrowth ν p a) :
    ∃ (s : ℕ) (D : ℝ), 0 < s ∧ 0 ≤ D ∧ ∀ n : ℕ, ∀ᶠ j in atTop,
      ∀ A : Finset (Fin n → Site),
        ∑ z ∈ A, ‖cutoffSpinCorrelation ν p (a j) z‖ *
          ∏ i, insertionDecay s (latticePoint (a j) (z i))
        ≤ D ^ n * Real.sqrt (n.factorial : ℝ) := by
  obtain ⟨s, D, hs, hD, h⟩ := hw
  refine ⟨s, D, hs, hD, fun n => ?_⟩
  cases n with
  | zero =>
    apply Eventually.of_forall
    intro j A
    have hcard : A.card ≤ 1 :=
      Finset.card_le_one_iff.mpr fun _ _ => Subsingleton.elim _ _
    simpa [cutoffSpinCorrelation] using (show (A.card : ℝ) ≤ 1 by exact_mod_cast hcard)
  | succ n => exact h _ (Nat.succ_pos n)

/-- Weighted correlation growth at each order gives a simultaneous joint limit
along a filter finer than the cutoff sequence. All orders use the same filter. -/
theorem exists_ultrafilter_cutoffJointConvergence {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hw : WeightedCorrelationGrowth ν p a) :
    ∃ (l : Filter ℕ) (_ : l.NeBot), l ≤ atTop ∧ ∃ M : MomentDistribution,
      ∀ n f, Tendsto (fun j => cutoffJointMoment ν p (a j) n f) l (𝓝 (M n f)) := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨s, D, _, hD, hw⟩ := weightedCorrelationGrowth_including_zero hw
  have hlim (n : ℕ) : ∃ L : Test 2 n →L[ℂ] ℂ,
      ∀ f, Tendsto (fun j => cutoffJointMoment ν p (a j) n f) u (𝓝 (L f)) := by
    let k := n * s
    let B := D ^ n * Real.sqrt (n.factorial : ℝ)
    let C := Real.sqrt (1 + (n : ℝ) * (2 + 1)) ^ k
    let q : Seminorm ℂ (Test 2 n) :=
      (Finset.Iic (k, k)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)
    let b (f : Test 2 n) : ℝ := B * (C * (2 ^ k * q f))
    have hq : Continuous q :=
      (schwartz_withSeminorms ℂ (Config 2 n) ℂ).continuous_finsetSup_seminorm _
    have hb : Continuous b := ((hq.const_mul _).const_mul _).const_mul _
    have hb0 : b 0 = 0 := by simp [b]
    let N (j : ℕ) := cutoffJointMomentLinear ν p (ha j) n
    have hbound : ∀ᶠ j in (u : Filter ℕ), ∀ f, ‖N j f‖ ≤ b f := by
      filter_upwards [(hw n).filter_mono hu] with j hj f
      have hcutoff := norm_cutoffJointMoment_le_weighted ν p (a j) s f
        (summable_norm_joint_latticePoint (ha j) n f) B hj
      have henv := growthSeminorm_le_schwartzSeminorm k f
      exact hcutoff.trans (mul_le_mul_of_nonneg_left henv (by positivity))
    obtain ⟨L, hL⟩ :=
      exists_clm_ultrafilter_limit_of_continuous_norm_bound u N hb hb0 hbound
    exact ⟨L, fun f => (hL f).1⟩
  choose M hM using hlim
  exact ⟨u, inferInstance, hu, M, hM⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
