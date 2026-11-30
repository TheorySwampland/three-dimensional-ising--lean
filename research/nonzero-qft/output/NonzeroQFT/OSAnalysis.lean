module

public import NonzeroQFT.OSCutoff
public import Mathlib.Analysis.Complex.Exponential

/-! Analytic estimates for joint test functions and their OS-I restrictions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped BigOperators Topology

/-- Pointwise convergence on the full joint Schwartz test spaces along a filter. -/
def CutoffJointConvergenceAlong (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) (M : MomentDistribution) (l : Filter ℕ) : Prop :=
  ∀ n (f : Test 2 n), Tendsto (fun j => cutoffJointMoment ν p (a j) n f) l (𝓝 (M n f))

/-- Sequential convergence on the full joint spaces, including collisions. -/
def CutoffJointConvergence (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) (M : MomentDistribution) : Prop :=
  CutoffJointConvergenceAlong ν p a M atTop

/-- Each fixed Euclidean motion has vanishing lattice moment defect on a fixed joint test.
See the symmetry result of the manuscript `rotation-audit.md`, §1. -/
def VanishingEuclideanDefect (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℕ → ℝ) : Prop :=
  ∀ n (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Point 2), Q.transpose * Q = 1 →
    ∀ f g : Test 2 n, (∀ x, g x = f (fun i => Q.mulVec (x i) + v)) →
      Tendsto (fun j => cutoffJointMoment ν p (a j) n g - cutoffJointMoment ν p (a j) n f)
        atTop (𝓝 0)

/-- Full joint distributions inherit Euclidean invariance from vanishing cutoff defects. -/
theorem CutoffJointConvergence.euclideanInvariant {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    (hc : CutoffJointConvergence ν p a M) (hd : VanishingEuclideanDefect ν p a) :
    IsEuclideanInvariant M := by
  intro n Q v hQ f g hfg
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hc n g).sub (hc n f)) (hd n Q v hQ f g hfg))

/-- A continuous joint distribution restricts to the OS space of tests flat at coincidences. -/
def restrictToZeroTests (M : MomentDistribution) : SchwingerFamily 2 :=
  fun n f => M n f.val

theorem restrictToZeroTests_continuous (M : MomentDistribution) (n : ℕ) :
    Continuous (restrictToZeroTests M n) :=
  (M n).continuous.comp continuous_subtypeVal

theorem restrictToZeroTests_linear (M : MomentDistribution) (n : ℕ) :
    IsLinearMap ℂ (restrictToZeroTests M n) := by
  constructor
  · intro f g
    exact map_add (M n) f.val g.val
  · intro c f
    exact map_smul (M n) c f.val

/-- The growth estimate on full joint Schwartz functions in
`regularity-transfer.md`, equation (0.3). -/
def FullTestGrowth (M : MomentDistribution) : Prop :=
  ∃ (s : ℕ) (D : ℝ), 0 < s ∧ 0 ≤ D ∧ ∀ n, 0 < n → ∀ f : Test 2 n,
    ‖M n f‖ ≤ D ^ n * Real.sqrt (n.factorial : ℝ) * growthSeminorm (n * s) f

private theorem growthSeminorm_nonneg {d n : ℕ} (s : ℕ) (f : Test d n) :
    0 ≤ growthSeminorm s f := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, k, _, dir, rfl⟩
  positivity

/-- Absorb the exponential factor in the all-arity Hermite estimate into one
factorial, obtaining OS II with exponent 3/2. -/
theorem FullTestGrowth.linearGrowth {M : MomentDistribution} (h : FullTestGrowth M) :
    LinearGrowth (restrictToZeroTests M) := by
  obtain ⟨s, D, hs, hD, hb⟩ := h
  refine ⟨s, Real.exp D, 1 + (1 / 2 : ℝ), hs, Real.exp_pos D, ?_⟩
  intro n hn f
  have hfact : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hpow : D ^ n ≤ Real.exp D * (n.factorial : ℝ) :=
    (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp D hD n)
  apply (hb n hn f.val).trans
  rw [Real.rpow_add hfact, Real.rpow_one, ← Real.sqrt_eq_rpow]
  apply mul_le_mul_of_nonneg_right _ (growthSeminorm_nonneg _ _)
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg (n.factorial : ℝ)))

/-- Normalization at arity zero follows by linearity from the empty real product. -/
theorem RepresentsFieldMoments.zero_point {μ : FieldLaw} {M : MomentDistribution}
    (h : RepresentsFieldMoments μ M) (f : Test 2 0) : M 0 f = f 0 := by
  obtain ⟨_, e, he, hM⟩ := h 0 Fin.elim0
  have hone : ∀ x, e x = 1 := by simpa using he
  have hMe : M 0 e = 1 := by simpa [mixedMoment] using hM
  have hf : f = (f 0) • e := by
    ext x
    simp [hone, Subsingleton.elim x (0 : Config 2 0)]
  calc
    M 0 f = M 0 ((f 0) • e) := congrArg (M 0) hf
    _ = f 0 := by simp [hMe]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
