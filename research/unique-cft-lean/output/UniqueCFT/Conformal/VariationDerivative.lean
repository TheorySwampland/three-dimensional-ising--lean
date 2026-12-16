module

public import UniqueCFT.Conformal.VariationSupport
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform differentiation in the compact test window. This estimate
needs no global bound on a special conformal map near its pole. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D Filter Metric Set
open scoped Topology ContDiff

@[simp] theorem timePullbackValue_zero (Δ : ℝ) (f : RealTest) (y : Point 2) :
    timePullbackValue Δ f 0 y = f y := by
  simp [timePullbackValue, specialMap, specialDenom, sqLength]

/-- Differentiating the inverse map changes the sign of the velocity.
The volume and field weights together yield the factor Δ − 3. -/
theorem hasDerivAt_timePullbackValue (Δ : ℝ) (f : RealTest) (y : Point 2) :
    HasDerivAt (fun t => timePullbackValue Δ f t y) (timeWardVariation Δ f y) 0 := by
  let e : Point 2 := -Pi.single 0 (1 : ℝ)
  have hd : specialDenom ((0 : ℝ) • e) y = 1 := by simp [specialDenom, sqLength]
  have hz : specialMap ((0 : ℝ) • e) y = y := by simp [specialMap, specialDenom, sqLength]
  have hp : 0 < specialDenom ((0 : ℝ) • e) y := by rw [hd]; exact one_pos
  have hm := hasDerivAt_specialMap hp
  have hw := (hasDerivAt_specialDenom hp).rpow_const (p := Δ - 3) (Or.inl hp.ne')
  have hf := (f.differentiable _).hasFDerivAt.comp_hasDerivAt 0 hm
  apply (hf.mul hw).congr_deriv ?_ |>.congr_of_eventuallyEq
  · filter_upwards [(hasDerivAt_specialDenom hp).continuousAt.eventually (lt_mem_nhds hp)]
      with t ht
    change 0 < specialDenom (t • e) y at ht
    simp only [timePullbackValue, neg_smul, e, smul_neg, Pi.mul_apply, Function.comp_apply] at ht ⊢
    rw [ite_eq_left ht]
  · have hv : wardVector e y = -wardVector (Pi.single 0 1) y := by
      simp only [e, wardVector, neg_dotProduct, mul_neg, neg_smul, smul_neg]
      abel
    simp only [Function.comp_apply, hz, hd, Real.one_rpow, hv, map_neg, timeWardVariation]
    simp only [e, neg_dotProduct, single_dotProduct]
    ring

/-- On each fixed compact set the linearization error is uniformly
little-o of the parameter. -/
theorem timePullbackValue_uniform (Δ : ℝ) (f : RealTest) {K : Set (Point 2)}
    (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K,
      |timePullbackValue Δ f t y - (f y + t * timeWardVariation Δ f y)| ≤ ε * |t| := by
  let F := fun p : ℝ × Point 2 => timePullbackValue Δ f p.1 p.2
  let G := fun p : ℝ × Point 2 => fderiv ℝ F p (1, 0)
  let D := fun p : ℝ × Point 2 => specialDenom ((-p.1) • Pi.single 0 (1 : ℝ)) p.2
  have d0 (y : Point 2) : 0 < D (0, y) := by simp [D, specialDenom, sqLength]
  have hd (p : ℝ × Point 2) (hp : 0 < D p) : ContDiffAt ℝ ∞ F p :=
    contDiffAt_timePullbackValue Δ f hp
  have hg (t : ℝ) (y : Point 2) (hp : 0 < D (t, y)) :
      HasDerivAt (fun s => timePullbackValue Δ f s y) (G (t, y)) t := by
    have hline : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
    have hd' : HasFDerivAt F (fderiv ℝ F (t, y)) (t, y) :=
      ((hd (t, y) hp).differentiableAt (by simp)).hasFDerivAt
    exact hd'.comp_hasDerivAt t hline
  have hg₀ (y : Point 2) : G (0, y) = timeWardVariation Δ f y :=
    (hg 0 y (d0 y)).unique (hasDerivAt_timePullbackValue Δ f y)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K,
      0 < D (t, y) ∧ ‖G (t, y) - G (0, y)‖ ≤ ε := by
    apply eventually_on_compact_fiber hK
    intro y _
    have hd' : Continuous D := by unfold D specialDenom sqLength dotProduct; fun_prop
    have hgc : ContinuousAt G (0, y) :=
      ((hd _ (d0 y)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    have hbase : ContinuousAt (fun p : ℝ × Point 2 => ((0 : ℝ), p.2)) (0, y) := by fun_prop
    have hdiff : ContinuousAt (fun p : ℝ × Point 2 => ‖G p - G (0, p.2)‖) (0, y) :=
      (hgc.sub (hgc.comp (g := G) (f := fun p : ℝ × Point 2 => ((0 : ℝ), p.2)) (x := (0, y)) hbase)).norm
    have hsmall := hdiff.eventually (gt_mem_nhds (by simpa using hε :
      ‖G (0, y) - G (0, y)‖ < ε))
    filter_upwards [(hd'.tendsto (0, y)).eventually (lt_mem_nhds (d0 y)), hsmall] with p hp hus
    exact ⟨hp, hus.le⟩
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [ball_mem_nhds (0 : ℝ) hr] with t ht
  intro y hy
  have hbound := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => timePullbackValue Δ f s y - s * G (0, y))
    (f' := fun s => G (s, y) - G (0, y))
    (fun s hs => ((hg s y (hr' hs y hy).1).sub
      ((hasDerivAt_id' s).mul_const (G (0, y)) |>.congr_deriv
        (one_mul (G (0, y))))).hasDerivWithinAt)
    (fun _ hs => (hr' hs y hy).2) (mem_ball_self hr) ht
  rw [← hg₀, add_comm, ← sub_sub]
  simpa only [timePullbackValue_zero, zero_mul, sub_zero, Real.norm_eq_abs] using hbound

/-- The whole family admits one nonnegative Schwartz envelope for its
first-order errors, with arbitrarily small linear coefficient. -/
theorem timePullback_linearization (Δ : ℝ) {f g : RealTest}
    (hc : HasCompactSupport (f : Point 2 → ℝ)) (hg : ∀ y, g y = timeWardVariation Δ f y) :
    ∃ χ : RealTest, (∀ y, 0 ≤ χ y) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y, |timePullback Δ f t y - (f y + t * g y)| ≤ ε * |t| * χ y := by
  obtain ⟨R, hR, hsub, hs⟩ := timePullbackValue_common_support Δ hc
  let b : ContDiffBump (0 : Point 2) := ⟨R, R + 1, hR, lt_add_one R⟩
  let χ : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  refine ⟨χ, fun _ => b.nonneg, fun ε hε => ?_⟩
  filter_upwards [eventually_timePullback_apply Δ hc, hs, timePullbackValue_uniform Δ f
    (isCompact_closedBall (0 : Point 2) R) ε hε] with t ht hu hv
  intro y
  rw [ht, hg]
  by_cases hy : y ∈ closedBall (0 : Point 2) R
  · have he : χ y = 1 := b.one_of_mem_closedBall hy
    rw [he, mul_one]
    exact hv y hy
  · have hf : y ∉ tsupport (f : Point 2 → ℝ) :=
      fun h => hy (ball_subset_closedBall (hsub h))
    have hz : timePullbackValue Δ f t y = 0 := by
      by_contra hn
      exact hy (ball_subset_closedBall (hu.1 hn))
    simp only [hz, timeWardVariation, fderiv_of_notMem_tsupport ℝ hf,
      image_eq_zero_of_notMem_tsupport hf, zero_apply, neg_zero, mul_zero, add_zero,
      sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg hε.le (abs_nonneg _)) b.nonneg

end UniqueCFT
end
