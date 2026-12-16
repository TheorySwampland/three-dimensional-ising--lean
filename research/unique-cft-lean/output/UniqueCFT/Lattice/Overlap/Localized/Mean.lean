module

public import UniqueCFT.Lattice.Overlap.Exterior
public import UniqueCFT.Lattice.Overlap.Localized.Window

/-! A fixed local radius controls the normalized posterior means at the
chosen sites. This radius may be chosen smaller than the patch width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory ProbabilityTheory Real Observation Observation.Gibbs
open Observation.Mixture Gaussian
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {R T s t C L ε d A Q : ℝ}
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {D I : Finset Site} {v : ↥D → B} {a : ↥I → B}

/-- The local input needs only the deterministic site weights and a
range property. No comparison of the global likelihood to pure noise
is required. -/
theorem exterior_mean_bound_at (hd : DoseThreshold ν L ε d) (hL : 2 ≤ L)
    (hε : ε ≤ 1) (hsmall : ε ≤ gradientThreshold 2)
    (hA : 0 ≤ A) (hArm : ArmError ν A) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hQ : 0 < Q) (hq : axialCorrelation ν ⌊s⌋₊ ≤ Q * axialCorrelation ν ⌊R⌋₊)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a)
    (hvis : InteractionRange v a s (L * t))
    {X : Type*} (r : X → ↥D) (x : X)
    (hm : ∀ i : ↥(localBox (r x) s),
      ‖v (localInclusion (r x) s i)‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k : ↥(visible v a (r x) s), ‖a k.val‖ ^ 2 ≤ d / varianceScale ν t) :
    SquareExpBound (inputLaw a) (fun y => signalMean (exteriorPrior v y) (gridSignal ν R r) x)
      (meanRate Q) (meanCost A) := by
  let P := localInput v a (r x) s
  let i := localCenter (r x) s
  let e := localInclusion (r x) s
  let w := fun j => v (e j)
  have hw : Signal.Orthogonal w := fun _ _ h => hv (e.injective.ne h)
  have hbox := hd.localBox hL hs (r x) w hm
  have hpair := measurePreserving_report (gridPrior I) (inputSignal a) (gridPrior_nonneg I)
  have hnear := measurePreserving_report (gridPrior I) P (gridPrior_nonneg I)
  have hP := isDensity (gridPrior I) P (gridPrior_nonneg I) (gridPrior_sum I)
  have h₂ := hvis.visible_moment ha hs ht hd hε hsmall (r x) hi
  have m (σ : ↥D → Bool) : Measurable (fun z => exteriorPrior v (report (inputSignal a) z) σ) :=
    (measurable_exteriorPrior v σ).comp (measurable_report (inputSignal a))
  refine square_of_realization (f := fun y => signalMean (exteriorPrior v y)
    (gridSignal ν R r) x) hpair ?_ ?_
  · unfold signalMean
    exact Finset.measurable_sum _ fun σ _ => (measurable_exteriorPrior v σ).mul_const _
  refine gridSignal_mean_bound (P := fun z => exteriorPrior v (report (inputSignal a) z))
    (s := s) (r := id) (v := w) (ν := ν) (R := R) r x m hbox hw hε i hQ hq hP h₂ hnear hA ?_
  refine Filter.Eventually.of_forall fun z => ?_
  exact exterior_spin_error hArm hs hv (r x) a z

/-- Fixed positive exponential rate and a uniform bound, simultaneously
over the two lattice resolutions, finite domains and masks. -/
def LocalMeans (ν : CriticalState) (C L δ t N : ℝ) : Prop :=
  ∀ {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {D I : Finset Site} {v : ↥D → B} {a : ↥I → B} {R T : ℝ},
    1 ≤ δ * R → 1 ≤ δ * T →
    Signal.Orthogonal v → Signal.Orthogonal a →
    InteractionRange v a (δ * R) (L * (δ * T)) →
    ∀ {X : Type} (r : X → ↥D) (x : X), SiteDose ν C δ R T v a (r x) →
      SquareExpBound (inputLaw a) (fun y => signalMean (exteriorPrior v y) (gridSignal ν R r) x) t N

/-- The choice of localization fraction requires no field limit. -/
theorem exists_local_means (ν : CriticalState) (hC : 0 < C) (hL : 2 ≤ L)
    {l : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) :
    ∃ δ t N : ℝ, 0 < δ ∧ δ ≤ l ∧ 0 < t ∧ LocalMeans ν C L δ t N := by
  let ε := min 1 (gradientThreshold 2)
  have hε : 0 < ε := lt_min one_pos (gradientThreshold_pos (by norm_num))
  obtain ⟨d, hd, hth⟩ := exists_dose_threshold ν (by linarith : 0 < L) hε
  obtain ⟨θ, hθ, hθ'⟩ := small_relative_weight ν hC hd
  let δ := min l θ
  have hδ : 0 < δ := lt_min hl hθ
  obtain ⟨_, γ, F, _, _, _, hF, hf, _⟩ := sliding_and_dose ν
  obtain ⟨A, hA, hArm⟩ := exists_arm_error ν
  let Q := F ^ 2 * δ ^ (-(2 * γ))
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨δ, meanRate Q, meanCost A, hδ, min_le_left _ _, meanRate_pos hQ, ?_⟩
  have hlocal (R : ℝ) (hr : 1 ≤ δ * R) :
      C / varianceScale ν R ≤ d / varianceScale ν (δ * R) := by
    have hR := pos_of_mul_pos_right (zero_lt_one.trans_le hr) hδ.le
    exact hθ' _ _ hr (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
  intro B instB innerB measB borB dimB D I v a R T hs ht hv ha hvis X r x hdose
  have hq := axial_window_comparison hF (fun r R hs hr => (hf r R hs hr).1) hδ
    ((min_le_left _ _).trans hl₁) hs
  exact exterior_mean_bound_at hth hL (min_le_left _ _) (min_le_right _ _) hA.le hArm hs ht
    hQ hq hv ha hvis r x (fun j => (hdose.model hs j).trans (hlocal R hs))
    (fun j => (hdose.input hs j).trans (hlocal T ht))

end UniqueCFT.Overlap
end

