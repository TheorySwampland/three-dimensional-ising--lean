module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Limit
public import ConstructiveQFT.OsterwalderSchraderAxiom.LinearGrowth
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! OS reconstruction, connected correlations, and scale and conformal covariance of a single field. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped BigOperators Topology

/-- Complex tempered distributions on all joint configurations of the insertions. -/
abbrev MomentDistribution : Type := (n : ℕ) → Test 2 n →L[ℂ] ℂ

/-- Evaluating the distributions on product tests gives the finite mixed moments of μ. -/
def RepresentsFieldMoments (μ : FieldLaw) (M : MomentDistribution) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest),
    Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure ∧
    ∃ tensor : Test 2 n, (∀ x, tensor x = (∏ i, f i (x i) : ℝ)) ∧
      M n tensor = (mixedMoment μ f : ℂ)

/-- All Euclidean motions preserve the moments, including at coincident insertions. -/
def IsEuclideanInvariant (M : MomentDistribution) : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Point 2), Q.transpose * Q = 1 →
    ∀ f g : Test 2 n, (∀ x, g x = f (fun i => Q.mulVec (x i) + v)) → M n g = M n f

/-- Precompose a real Schwartz test with reflection through the time-zero plane. -/
def reflectTest (f : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.piCongrRight (fun i : Fin 3 =>
      if i = 0 then ContinuousLinearEquiv.neg ℝ (M := ℝ)
      else ContinuousLinearEquiv.refl ℝ ℝ)) f

@[simp] theorem reflectTest_apply (f : RealTest) (x : Point 2) :
    reflectTest f x = f (timeReflection 2 x) := by
  unfold reflectTest
  apply congrArg (fun y : Point 2 => f y)
  funext i
  by_cases hi : i = 0 <;> simp [timeReflection, hi]

/-- The Euclidean-invariant moments of μ restrict to a scalar OS family with OS II growth. -/
def HasOSMoments (μ : FieldLaw) : Prop :=
  ∃ (M : MomentDistribution) (S : OsterwalderSchraderFamily 2),
    RepresentsFieldMoments μ M ∧ IsEuclideanInvariant M ∧
    (∀ (n : ℕ) (f : ZeroTest 2 n), S.S n f = M n f.val) ∧
    LinearGrowth S.S

/-- Some compactly supported positive-time test yields a nonzero one-field OS vector. -/
def HasPositiveReflectedPairing (μ : FieldLaw) : Prop :=
  ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧
    tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧
    0 < ∫ ω : TemperedField, ω (reflectTest f) * ω f ∂μ.toMeasure

/-- Real functions representing the magnetization field correlations at distinct insertion points.
Their values at collisions are unrestricted. -/
abbrev CorrelationKernel : Type := (n : ℕ) → Config 2 n → ℝ

open scoped ContDiff in
/-- Off the coincidence diagonals, the moment distributions of μ have smooth densities K. -/
def RepresentsSeparatedMoments (μ : FieldLaw) (K : CorrelationKernel) : Prop :=
  ∃ M : MomentDistribution, RepresentsFieldMoments μ M ∧
    ∀ n : ℕ, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x} ∧
      ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
        Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) →
        let integrand := fun x => (K n x : ℂ) * f x
        Integrable integrand volume ∧ M n f = ∫ x, integrand x

/-- Pull a Schwartz function back by the dilation x ↦ r x. -/
def dilateTest (r : ℝ) (hr : 0 < r) : RealTest →L[ℝ] RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : Point 2 ≃L[ℝ] Point 2)

/-- A scalar field of dimension Δ is homogeneous in law. The factor r^(Δ-3)
includes the volume Jacobian because the tests are pulled back by x ↦ r x. -/
def IsScaleCovariant (μ : FieldLaw) (Δ : ℝ) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r) (n : ℕ) (f : Fin n → RealTest),
    μ.toMeasure.map (fun ω : TemperedField => fun i => ω (dilateTest r hr (f i))) =
      μ.toMeasure.map (fun ω : TemperedField => fun i => r ^ (Δ - 3) * ω (f i))

/-- Some real smeared field has a law different from every real Gaussian,
including a Gaussian of variance zero. -/
def HasNonGaussianMarginal (μ : FieldLaw) : Prop :=
  ∃ f : RealTest, ∀ (m : ℝ) (v : NNReal),
    μ.toMeasure.map (fun ω : TemperedField => ω f) ≠ ProbabilityTheory.gaussianReal m v

/-- The Euclidean radial coordinate of a spacetime point. -/
noncomputable def radius (x : Point 2) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- Each insertion of the magnetization field transforms with dimension Δ under similarities and unit inversion,
which generate the conformal group of the compactified space. Inversion is evaluated away from its pole. -/
def IsConformallyCovariant (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ (n : ℕ) (x : Config 2 n), Function.Injective x →
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      K n (fun i => r • Q.mulVec (x i) + v) = r ^ (-(n : ℝ) * Δ) * K n x) ∧
    ((∀ i, x i ≠ 0) → K n (fun i => ((radius (x i)) ^ 2)⁻¹ • x i) =
      (∏ i, radius (x i) ^ (2 * Δ)) * K n x)

/-- Along a ray with nonzero direction, the two-point kernel scales with weight 2Δ. -/
theorem IsConformallyCovariant.two_point_on_ray {Δ : ℝ} {K : CorrelationKernel}
    (hcov : IsConformallyCovariant Δ K) (x u : Point 2) (hu : u ≠ 0) (r : ℝ) (hr : 0 < r) :
    K 2 ![r • u + x, x] = r ^ (-2 * Δ) * K 2 ![u, 0] := by
  have hinj : Function.Injective ![u, (0 : Point 2)] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hpair : (fun i => r • (![u, (0 : Point 2)] i) + x) = ![r • u + x, x] := by
    funext i
    fin_cases i <;> simp
  have h := (hcov 2 ![u, 0] hinj).1 1 x r (by simp) hr
  simpa only [Matrix.one_mulVec, Nat.cast_ofNat, hpair] using h

/-- The connected correlation of smeared fields, given by moment–cumulant inversion
over partitions of the insertion labels, with zeroth cumulant zero. -/
def connectedMoment (μ : FieldLaw) {n : ℕ} (f : Fin n → RealTest) : ℝ :=
  if n = 0 then 0 else
    ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
      (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) *
        ∏ b ∈ π.parts, ∫ ω : TemperedField, ∏ i ∈ b, ω (f i) ∂μ.toMeasure

/-- A higher connected correlation of the magnetization field survives with pairwise disjoint closed supports. -/
def HasSeparatedConnectedMoment (μ : FieldLaw) : Prop :=
  ∃ (n : ℕ) (f : Fin n → RealTest), 3 ≤ n ∧
    Pairwise (fun i j => Disjoint (tsupport (f i : Point 2 → ℝ)) (tsupport (f j : Point 2 → ℝ))) ∧
    connectedMoment μ f ≠ 0

/-- A continuum magnetization field attained along one subsequence in law and moments.
Its centered moments satisfy OS reconstruction and have a positive one-field OS norm. -/
def IsQFTTangent (ν : CriticalState) (μ : FieldLaw) : Prop :=
  (∃ (a : ℕ → ℝ) (z : ℝ → FieldUnit), IsMesh a ∧ IsFieldLimit ν atTop a z μ) ∧
    (∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0) ∧
    HasOSMoments μ ∧ HasPositiveReflectedPairing μ

/-- The full field law scales with the same dimension that governs its conformally
covariant separated correlations. -/
def IsConformalField (μ : FieldLaw) (Δ : ℝ) : Prop :=
  IsScaleCovariant μ Δ ∧
    ∃ K : CorrelationKernel, RepresentsSeparatedMoments μ K ∧ IsConformallyCovariant Δ K

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
