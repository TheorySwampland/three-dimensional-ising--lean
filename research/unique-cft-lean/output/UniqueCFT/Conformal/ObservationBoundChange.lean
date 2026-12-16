module

public import UniqueCFT.Conformal.ObservationBoundJacobian
public import UniqueCFT.Conformal.VariationSupport

/-! Exact change of variables for a smeared observation. The same test
pullback works for every microscopic signal, including discontinuous
step functions on the all-even lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

/-- The regular domain of a special conformal transformation. -/
def specialDomain (b : Point 2) : Set (Point 2) := {x | 0 < specialDenom b x}

theorem measurableSet_specialDomain (b : Point 2) : MeasurableSet (specialDomain b) := by
  have h : Continuous (specialDenom b) := by
    unfold specialDenom sqLength dotProduct
    fun_prop
  exact (isOpen_lt continuous_const h).measurableSet

theorem specialMap_image (b : Point 2) : specialMap b '' specialDomain b = specialDomain (-b) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change 0 < specialDenom (-b) (specialMap b x)
    rw [specialDenom_neg_specialMap hx]
    exact inv_pos.mpr hx
  · intro hy
    refine ⟨specialMap (-b) y, ?_, ?_⟩
    · change 0 < specialDenom b _
      simpa only [neg_neg] using
        (show 0 < specialDenom (- -b) (specialMap (-b) y) by
          rw [specialDenom_neg_specialMap hy]
          exact inv_pos.mpr hy)
    · simpa only [neg_neg] using specialMap_neg_specialMap hy

/-- Transfer a test to the image coordinates with the correct Jacobian
power. The dimension contributes three and the signal contributes Δ. -/
theorem integral_specialMap (b : Point 2) (Δ : ℝ) (f g : Point 2 → ℝ) :
    (∫ x in specialDomain b,
      f x * specialDenom b x ^ (-Δ) * g (specialMap b x)) =
    ∫ y in specialDomain (-b),
      f (specialMap (-b) y) * specialDenom (-b) y ^ (Δ - 3) * g y := by
  have him : specialMap (-b) '' specialDomain (-b) = specialDomain b := by
    rw [specialMap_image, neg_neg]
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_specialDomain (-b))
    (f' := specialDifferential (-b))
    (fun _ hy => (hasFDerivAt_specialMap hy).hasFDerivWithinAt)
    (fun _ hx _ hy => specialMap_injective hx hy)]
  refine setIntegral_congr_fun (measurableSet_specialDomain _) fun y hy => ?_
  change 0 < specialDenom (-b) y at hy
  have hinv := specialMap_neg_specialMap hy
  have hden := specialDenom_neg_specialMap hy
  rw [neg_neg] at hinv hden
  rw [abs_det_specialDifferential hy, hden, hinv, smul_eq_mul,
    Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv, Real.rpow_sub hy]
  norm_num
  ring

/-- The spacetime parameter of the positive-time deformation. -/
def timeParameter (h : ℝ) : Point 2 := h • Pi.single 0 1

theorem integral_timePullbackValue {f : RealTest} {h : ℝ}
    (hreg : ∀ x, f x ≠ 0 → 0 < specialDenom (timeParameter h) x)
    (Δ : ℝ) (g : Point 2 → ℝ) :
    (∫ x, f x * specialDenom (timeParameter h) x ^ (-Δ) *
      g (specialMap (timeParameter h) x)) =
    ∫ y, timePullbackValue Δ f h y * g y := by
  have ht : (-h) • Pi.single 0 (1 : ℝ) = -(timeParameter h) := neg_smul _ _
  have he := integral_specialMap (timeParameter h) Δ f g
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at he
  · rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := specialDomain (-(timeParameter h)))
      (f := fun y => timePullbackValue Δ f h y * g y)]
    · refine setIntegral_congr_fun (measurableSet_specialDomain _) fun y hy => ?_
      simp only [timePullbackValue, ht, ite_eq_left
        (show 0 < specialDenom (-(timeParameter h)) y from hy)]
    · intro y hy
      simp only [timePullbackValue, ht, ite_eq_right
        (show ¬ 0 < specialDenom (-(timeParameter h)) y from hy), zero_mul]
  · intro x hx
    have hz : f x = 0 := by_contra fun hn => hx (hreg x hn)
    rw [hz, zero_mul, zero_mul]

/-- The interval on which the formula holds does not depend on g.
In particular it is fixed before taking a microscopic limit. -/
theorem eventually_integral_timePullback (Δ : ℝ) {f : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ g : Point 2 → ℝ,
      (∫ x, f x * specialDenom (timeParameter h) x ^ (-Δ) *
        g (specialMap (timeParameter h) x)) =
      ∫ y, timePullback Δ f h y * g y := by
  obtain ⟨R, _, hs, hdom⟩ := timePullbackValue_common_support Δ hf
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).neg
  filter_upwards [hn.eventually hdom, eventually_timePullback_apply Δ hf] with h hh he
  have hr (x) (hx : f x ≠ 0) : 0 < specialDenom (timeParameter h) x := by
    have hx' := hh.2 x (Metric.ball_subset_closedBall
      (hs (subset_tsupport (f : Point 2 → ℝ) hx)))
    simpa only [neg_neg, timeParameter] using hx'
  intro g
  simp_rw [he]
  exact integral_timePullbackValue hr Δ g

end UniqueCFT.Observation
end
