module

public import UniqueCFT.Conformal.ObservationBoundReport
public import UniqueCFT.Lattice.Observation.CellReadout
public import UniqueCFT.Observation.MaskParameterGrid

/-! All dyadic test truncations in one finite spatial family. The
variance of a difference of test vectors is the integral of the squared
test in the deleted ball, with the original noise attenuation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling
open scoped RealInnerProductSpace

instance finite_testRadii (s : Scale) : Finite {u : ℝ // s.TestRadius u} :=
  s.finite_testRadius.to_subtype

/-- The truncation inventory is fixed before the microscopic mesh. -/
abbrev TruncatedIndex (s : Scale) (N K : ℕ) :=
  ↥(grid N K) × {u : ℝ // s.TestRadius u}

/-- Delete a closed ball in the test profile, keeping the original
white-noise normalization. -/
def truncatedFamily (s : Scale) (N K : ℕ) (Δ : ℝ) (f : RealTest) :
    SpatialFamily (volume : Measure (Point 2)) (TruncatedIndex s N K) where
  profile i := outsideTest (testProfile Δ s.N f) (center (width N i.1.val.1) i.1.val.2) i.2
  mem _ := (testProfile_memLp _ _ _).indicator measurableSet_closedBall.compl.nullMeasurableSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗᵢ[ℝ] ProfileSpace} {v w : E} {Δ A u : ℝ} {f : RealTest}
    {s : Scale} {N K : ℕ} {c : Point 2}

/-- A fixed spatial realization of a truncated test vector. -/
def OutsideVector (Δ A : ℝ) (f : RealTest) (c : Point 2) (u : ℝ)
    (L : E →ₗᵢ[ℝ] ProfileSpace) (v : E) : Prop :=
  (L v : Point 2 → ℝ) =ᵐ[volume] outsideTest (testProfile Δ A f) c u

theorem truncatedFamily_spec (s : Scale) (N K : ℕ) (Δ : ℝ) (f : RealTest)
    (i : TruncatedIndex s N K) :
    OutsideVector Δ s.N f (center (width N i.1.val.1) i.1.val.2) i.2 (truncatedFamily s N K Δ f).span.subtypeₗᵢ
      ((truncatedFamily s N K Δ f).vector i) :=
  (truncatedFamily s N K Δ f).vector_ae i

theorem OutsideVector.difference (hw : OutsideVector Δ A f c u L w)
    (hv : TestVector Δ A f L v) :
    (L (v - w) : Point 2 → ℝ) =ᵐ[volume] (Metric.closedBall c u).indicator (testProfile Δ A f) := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (L v) (L w), hv, hw] with x hx hx' hx''
  rw [hx, Pi.sub_apply, hx', hx'', outsideTest]
  by_cases h : x ∈ Metric.closedBall c u <;> simp [h]

/-- Exact second moment of the increment in standard Gaussian noise. -/
theorem OutsideVector.norm_sub_sq (hw : OutsideVector Δ A f c u L w)
    (hv : TestVector Δ A f L v) (hA : 0 < A) :
    ‖v - w‖ ^ 2 = A ^ (2 * Δ - 3) * ∫ x in Metric.closedBall c u, f x ^ 2 := by
  have hp : ((A ^ (3/2 - Δ))⁻¹) ^ 2 = A ^ (2 * Δ - 3) := by
    rw [← Real.rpow_neg hA.le, ← Real.rpow_mul_natCast hA.le, Nat.cast_ofNat,
      show -(3/2 - Δ) * 2 = 2 * Δ - 3 by ring]
  rw [← real_inner_self_eq_norm_sq, inner_of_profiles (hw.difference hv) (hw.difference hv),
    ← integral_indicator measurableSet_closedBall, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases h : x ∈ Metric.closedBall c u
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ← sq, testProfile, mul_pow, hp]
  · simp [h]

/-- At radius two every point of the central test has been removed. -/
theorem OutsideVector.zero (hw : OutsideVector Δ A f c 2 L w)
    (hc : ‖c‖ ≤ 1) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1/2) : w = 0 := by
  apply L.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hw, Lp.coeFn_zero ℝ 2 (volume : Measure (Point 2))] with x hx hzero
  rw [hx, hzero, Pi.zero_apply, outsideTest]
  by_cases h : f x = 0
  · simp [Set.indicator, testProfile, h]
  · have hx' : x ∈ Metric.closedBall c 2 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hf x h])
    simp [hx']

end UniqueCFT.Observation.Spin
end
