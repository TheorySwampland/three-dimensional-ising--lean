module

public import NonzeroQFT.OSCorrelationPositivity
public import NonzeroQFT.OSSymmetry
public import NonzeroQFT.OSTensorPower

/-! Translation-uniform domination on compact blocks by even moments of real tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped Topology

/-- A positive lattice correlation measure preserves pointwise domination. -/
theorem CriticalState.norm_cutoffJointMoment_le_re (ν : CriticalState)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a) {n : ℕ} (f g : Test 2 n)
    (A : ℝ) (hfg : ∀ x, ‖f x‖ ≤ A * (g x).re) :
    ‖cutoffJointMoment ν.val p a n f‖ ≤ A * (cutoffJointMoment ν.val p a n g).re := by
  let C (z : Fin n → Site) := cutoffSpinCorrelation ν.val p a z
  let X (z : Fin n → Site) := fun i => latticePoint a (z i)
  have hf := hasSum_cutoffSpinCorrelation ν.val p a f (summable_norm_joint_latticePoint ha n f)
  have hg := hasSum_cutoffSpinCorrelation ν.val p a g (summable_norm_joint_latticePoint ha n g)
  have hre := hg.mapL Complex.reCLM
  apply le_of_tendsto_of_tendsto' hf.norm (tendsto_const_nhds.mul hre)
  intro S
  change ‖∑ z ∈ S, (C z : ℂ) * f (X z)‖ ≤ A * ∑ z ∈ S, ((C z : ℂ) * g (X z)).re
  rw [Finset.mul_sum]
  apply norm_sum_le_of_le
  intro z _
  have hc : 0 ≤ C z := ν.cutoffSpinCorrelation_nonneg p ha z
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Complex.re_ofReal_mul]
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hfg (X z)) hc

/-- Pointwise domination on joint tests passes to a limit of positive lattice
correlation measures. -/
theorem CutoffJointConvergenceAlong.norm_le_re {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val p a M l) (ha : ∀ j, 0 < a j)
    {n : ℕ} (f g : Test 2 n) (A : ℝ) (hfg : ∀ x, ‖f x‖ ≤ A * (g x).re) :
    ‖M n f‖ ≤ A * (M n g).re :=
  le_of_tendsto_of_tendsto' (hc n f).norm
    (tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp (hc n g)))
    (fun j => ν.norm_cutoffJointMoment_le_re p (ha j) f g A hfg)

/-- A positive constant controlling domination by two tensor blocks, independent
of either block's translation. -/
def clusterDominationConstant (μ : FieldLaw) (n m : ℕ) (ψ φ : RealTest) : ℝ :=
  1 + (∫ ω : TemperedField, (ω ψ) ^ (2 * n) ∂μ.toMeasure) +
    ∫ ω : TemperedField, (ω φ) ^ (2 * m) ∂μ.toMeasure

private theorem evenPower_nonneg (x : ℝ) (n : ℕ) : 0 ≤ x ^ (2 * n) := by
  simpa [Nat.mul_comm 2 n, pow_mul] using sq_nonneg (x ^ n)

theorem clusterDominationConstant_pos (μ : FieldLaw) (n m : ℕ) (ψ φ : RealTest) :
    0 < clusterDominationConstant μ n m ψ φ := by
  unfold clusterDominationConstant
  have h₁ : 0 ≤ ∫ ω : TemperedField, (ω ψ) ^ (2 * n) ∂μ.toMeasure :=
    integral_nonneg fun ω => evenPower_nonneg (ω ψ) n
  have h₂ : 0 ≤ ∫ ω : TemperedField, (ω φ) ^ (2 * m) ∂μ.toMeasure :=
    integral_nonneg fun ω => evenPower_nonneg (ω φ) m
  linarith

theorem integral_pow_translate {μ : FieldLaw} {M : MomentDistribution}
    (hrep : RepresentsFieldMoments μ M) (heuc : IsEuclideanInvariant M)
    (k : ℕ) (φ : RealTest) (v : Point 2) :
    (∫ ω : TemperedField, (ω (φ.compSubConstCLM ℝ v)) ^ k ∂μ.toMeasure) =
      ∫ ω : TemperedField, (ω φ) ^ k ∂μ.toMeasure := by
  let φv := φ.compSubConstCLM ℝ v
  obtain ⟨f, hf⟩ := exists_realTensor k (fun _ => φ)
  obtain ⟨g, hg⟩ := exists_realTensor k (fun _ => φv)
  have htrans := heuc k 1 (-v) (by simp) f g (fun x => by
    rw [hg, hf]
    simp [φv, sub_eq_add_neg])
  rw [hrep.apply_realTensor hg, hrep.apply_realTensor hf] at htrans
  simpa [mixedMoment, φv] using (Complex.ofReal_injective htrans)

theorem integrable_eval_pow {μ : FieldLaw} {M : MomentDistribution}
    (hrep : RepresentsFieldMoments μ M) (ψ : RealTest) (k : ℕ) :
    Integrable (fun ω : TemperedField => (ω ψ) ^ k) μ.toMeasure := by
  simpa using (hrep k (fun _ => ψ)).1

/-- A joint distribution dominated by two tensor blocks is bounded uniformly
in their relative translation. The block sizes may be zero. -/
theorem CutoffJointConvergenceAlong.norm_le_clusterDomination {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    {μ : FieldLaw} (hc : CutoffJointConvergenceAlong ν.val p a M l) (ha : ∀ j, 0 < a j)
    (hrep : RepresentsFieldMoments μ M) (heuc : IsEuclideanInvariant M)
    (n m : ℕ) (ψ φ : RealTest) (v : Point 2) (A : ℝ) (hA : 0 ≤ A) (T : Test 2 (n + m))
    (hT : ∀ x, ‖T x‖ ≤ A * ((∏ i : Fin n, ψ (x (Fin.castAdd m i))) *
      ∏ j : Fin m, φ (x (Fin.natAdd n j) - v))) :
    ‖M (n + m) T‖ ≤ A * clusterDominationConstant μ n m ψ φ := by
  let φv := φ.compSubConstCLM ℝ v
  let factors := Fin.append (fun _ : Fin n => ψ) (fun _ : Fin m => φv)
  obtain ⟨g, hg⟩ := exists_realTensor (n + m) factors
  have hpoint (x) : ‖T x‖ ≤ A * (g x).re := by
    simpa only [hg, Complex.ofReal_re, Fin.prod_univ_add, factors, Fin.append_left,
      Fin.append_right, φv, SchwartzMap.compSubConstCLM_apply] using hT x
  apply (hc.norm_le_re ha T g A hpoint).trans
  apply mul_le_mul_of_nonneg_left _ hA
  rw [hrep.apply_realTensor hg, Complex.ofReal_re]
  have hprod (ω : TemperedField) : (∏ i, ω (factors i)) = (ω ψ) ^ n * (ω φv) ^ m := by
    rw [Fin.prod_univ_add]
    simp [factors]
  unfold mixedMoment clusterDominationConstant
  simp_rw [hprod]
  have hi₁ := integrable_eval_pow hrep ψ (2 * n)
  have hi₂ := integrable_eval_pow hrep φv (2 * m)
  have hib : Integrable (fun ω : TemperedField => (ω ψ) ^ n * (ω φv) ^ m) μ.toMeasure := by
    simpa only [hprod] using (hrep (n + m) factors).1
  have hle := integral_mono hib (hi₁.add hi₂) (fun ω : TemperedField => by
    change (ω ψ) ^ n * (ω φv) ^ m ≤ (ω ψ) ^ (2 * n) + (ω φv) ^ (2 * m)
    rw [Nat.mul_comm 2 n, Nat.mul_comm 2 m, pow_mul, pow_mul]
    nlinarith [sq_nonneg ((ω ψ) ^ n - (ω φv) ^ m), sq_nonneg ((ω ψ) ^ n),
      sq_nonneg ((ω φv) ^ m)])
  simp only [Pi.add_apply] at hle
  rw [integral_add hi₁ hi₂, show (∫ ω, (ω φv) ^ (2 * m) ∂μ.toMeasure) = _ from
    integral_pow_translate hrep heuc (2 * m) φ v] at hle
  linarith

/-- Domination by a single tensor block, in the same constants as the
two-block estimate with an empty right block. -/
theorem CutoffJointConvergenceAlong.norm_le_singleDomination {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    {μ : FieldLaw} (hc : CutoffJointConvergenceAlong ν.val p a M l) (ha : ∀ j, 0 < a j)
    (hrep : RepresentsFieldMoments μ M) (heuc : IsEuclideanInvariant M)
    (n : ℕ) (ψ : RealTest) (A : ℝ) (hA : 0 ≤ A) (T : Test 2 n)
    (hT : ∀ x, ‖T x‖ ≤ A * ∏ i, ψ (x i)) :
    ‖M n T‖ ≤ A * clusterDominationConstant μ n 0 ψ 0 := by
  apply hc.norm_le_clusterDomination ha hrep heuc n 0 ψ 0 0 A hA T
  intro x
  simpa using hT x

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
