module

public import NonzeroQFT.AngularAELimit
public import NonzeroQFT.AngularAERepresentative
public import NonzeroQFT.JointMeasureDensityUnique

/-! The dense-set angular estimate with a continuous density implies the measurable version. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter

/-- The dense-set estimate of the manuscript implies the almost-everywhere interpolation
criterion for every measurable density of the same critical joint moments. -/
theorem HasSeparatedAngularGrowth.aeAngularGrowth_of_same_moments
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    {K H : CorrelationKernel} {l : Filter ℕ} [l.NeBot]
    (h : HasSeparatedAngularGrowth H) (hH : HasSeparatedMomentDensity M H)
    (hK : HasMeasurableSeparatedDensity M K) (hc : CutoffJointConvergenceAlong ν.val p a M l)
    (ha : ∀ k, 0 < a k) : HasAEAngularGrowth K := by
  apply HasAEAngularGrowth.congr (K := H) _ (fun _ hn he =>
    hH.ae_eq_of_hasMeasurableSeparatedDensity hK hn he)
  apply h.hasAEAngularGrowth (fun _ hn he => (hH _ hn he).1)
  intro n hn he i j hij x hx
  apply hH.density_rotation_invariant hn he (planeRotation i j (Real.pi / 2))
    (planeRotation_orthogonal hij _) _ hx
  intro g _ _
  have hzero : rotationTestCLM (planeRotation i j 0) (planeRotation_orthogonal hij 0) g = g :=
    SchwartzMap.ext fun y => by
      simp only [rotationTestCLM_apply, planeRotation_zero hij, Matrix.one_mulVec]
  simpa only [zero_add, hzero] using hc.planeRotation_periodic ha i j hij n g 0

/-- Testing one measurable version of a joint density is sufficient to test every
version. The density need only be identified almost everywhere. -/
theorem HasMeasurableSeparatedDensity.aeAngularGrowth_iff
    {M : MomentDistribution} {K H : CorrelationKernel}
    (hK : HasMeasurableSeparatedDensity M K) (hH : HasMeasurableSeparatedDensity M H) :
    HasAEAngularGrowth K ↔ HasAEAngularGrowth H :=
  hasAEAngularGrowth_congr fun n _ _ =>
    ae_eq_of_represents_separatedMoments (hK n).2.2.2 (hH n).2.2.2

end ConstructiveQFT.Model.Ising3D.ScalingLimit
