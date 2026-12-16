module

public import UniqueCFT.Conformal.ObservationBoundChange
public import UniqueCFT.Conformal.ObservationBoundSpinLimit
public import Mathlib.MeasureTheory.Function.L2Space

/-! Realization of the finite observation projections by spatial integrals.
Only the dose on the support of the original test enters the calculation.
The dose away from the test may change with the observation layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling
open scoped Topology RealInnerProductSpace

/-- One test against the report, divided by the strength of the core signal. -/
def testProfile (Δ N : ℝ) (f : RealTest) (x : Point 2) : ℝ :=
  (N ^ (3/2 - Δ))⁻¹ * f x

/-- The deterministic coefficient of a single spin in the transformed
spatial signal. The dose includes the mask and is zero outside the box. -/
def siteProfile (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P : Grid a)
    (dose : Point 2 → ℝ) (Δ h : ℝ) (z : Site) (x : Point 2) : ℝ :=
  (normalization ν p a)⁻¹ * (dose x * specialDenom (timeParameter h) x ^ (-Δ)) *
    if P.site (specialMap (timeParameter h) x) = z then 1 else 0

/-- The continuum variance of the unscaled test in white noise. -/
def testVariance (f : RealTest) : ℝ := ∫ x, f x ^ 2

variable {a R Δ N h : ℝ} {f : RealTest} {dose : Point 2 → ℝ}

theorem integral_testProfile_sq (hN : 0 < N) (Δ : ℝ) (f : RealTest) :
    (∫ x, testProfile Δ N f x * testProfile Δ N f x) =
      N ^ (2 * Δ - 3) * testVariance f := by
  have hp : ((N ^ (3/2 - Δ))⁻¹) ^ 2 = N ^ (2 * Δ - 3) := by
    rw [← Real.rpow_neg hN.le, ← Real.rpow_mul_natCast hN.le, Nat.cast_ofNat,
      show -(3/2 - Δ) * 2 = 2 * Δ - 3 by ring]
  simp only [testProfile, ← sq, mul_pow, hp, integral_const_mul, testVariance]

theorem testProfile_memLp (Δ N : ℝ) (f : RealTest) :
    MemLp (testProfile Δ N f) 2 volume :=
  (f.memLp 2 volume).const_mul _

theorem siteProfile_memLp (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (z : Site) (hd : MemLp
      (fun x => dose x * specialDenom (timeParameter h) x ^ (-Δ)) 2 volume) :
    MemLp (siteProfile ν p P dose Δ h z) 2 volume := by
  have hm : Measurable (specialMap (timeParameter h)) := by
    unfold specialMap specialDenom sqLength dotProduct
    fun_prop
  have hs : MeasurableSet {x | P.site (specialMap (timeParameter h) x) = z} :=
    (P.measurable.comp hm) (measurableSet_singleton z)
  have he : siteProfile ν p P dose Δ h z =
      {x | P.site (specialMap (timeParameter h) x) = z}.indicator
        (fun x => (normalization ν p a)⁻¹ * (dose x * specialDenom (timeParameter h) x ^ (-Δ))) := by
    funext x
    simp only [siteProfile, Set.indicator, Set.mem_ofPred_eq]
    split <;> simp
  rw [he]
  exact (hd.const_mul _).indicator hs.nullMeasurableSet

/-- The signed transformed test is supported in the fixed ball and
satisfies the exact change-of-variables identity for every signal. -/
structure RegularStep (Δ : ℝ) (f : RealTest) (R h : ℝ) : Prop where
  inside : Inside R (timePullback Δ f h)
  transfer : ∀ g : Point 2 → ℝ,
    (∫ x, f x * specialDenom (timeParameter h) x ^ (-Δ) * g (specialMap (timeParameter h) x)) =
      ∫ y, timePullback Δ f h y * g y

theorem eventually_regularStep (Δ : ℝ) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ h in 𝓝 (0 : ℝ), RegularStep Δ f R h ∧ RegularStep Δ f R (-h) := by
  obtain ⟨R, hR, hs⟩ := inside_timePullback Δ hf
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).neg
  have hi := eventually_integral_timePullback Δ hf
  refine ⟨R, hR, ?_⟩
  filter_upwards [hs, hi, hn.eventually hi] with h hh hp hm
  exact ⟨⟨hh.1, hp⟩, ⟨hh.2, hm⟩⟩

/-- The transformed site profile pairs with the fixed observation test
to give the exact integral of the transported test over that site's cell.
The change of variables is independent of the microscopic sampler. -/
theorem RegularStep.integral_siteProfile (hs : RegularStep Δ f R h)
    (hN : 0 < N) (hd : ∀ x, f x ≠ 0 → dose x = N ^ (3/2 - Δ))
    (ν : CriticalState) (p : NormalizationTest) (P : Grid a) (z : Site) :
    (∫ x, siteProfile ν p P dose Δ h z x * testProfile Δ N f x) =
      cellWeight ν p P R (timePullback Δ f h) z := by
  let g := fun y => if P.site y = z then (1 : ℝ) else 0
  have he (x) : siteProfile ν p P dose Δ h z x * testProfile Δ N f x =
      (normalization ν p a)⁻¹ *
        (f x * specialDenom (timeParameter h) x ^ (-Δ) * g (specialMap (timeParameter h) x)) := by
    unfold siteProfile testProfile g
    by_cases hx : f x = 0
    · simp [hx]
    rw [hd x hx]
    have hn := (Real.rpow_pos_of_pos hN (3/2 - Δ)).ne'
    field_simp
  simp_rw [he]
  rw [integral_const_mul, hs.transfer, cellWeight]
  congr 1
  have hm : MeasurableSet {x | P.site x = z} := P.measurable (measurableSet_singleton z)
  rw [← integral_indicator hm, localVolume, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [Set.indicator, Set.mem_ofPred_eq, g]
      split <;> simp
  · intro y hy
    have hz : timePullback Δ f h y = 0 := by
      by_contra hne
      exact hy (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hs.inside y hne))
    simp [Set.indicator, hz]

end UniqueCFT.Observation.Spin
end
