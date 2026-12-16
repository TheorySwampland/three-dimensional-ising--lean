module

public import UniqueCFT.Lattice.Overlap.Auxiliary

/-! Uniform normalized means in the actual exterior law. Only one fixed
localization fraction is needed, independently of boundary thickness or
of the number of ordinary labels in the collision estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory ProbabilityTheory Real Observation Observation.Gibbs
open Observation.Mixture Gaussian
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical RealInnerProductSpace

theorem square_of_realization {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {r : X → Y} {f : Y → ℝ} {p K : ℝ}
    (hr : MeasurePreserving r μ ν) (hf : Measurable f)
    (hh : SquareExpBound μ (f ∘ r) p K) : SquareExpBound ν f p K := by
  have hm : Measurable (fun y => exp (p * f y ^ 2)) := by fun_prop
  refine ⟨(hr.integrable_comp hm.aestronglyMeasurable).mp hh.integrable, ?_⟩
  rw [← hr.map_eq, integral_map hr.aemeasurable hm.aestronglyMeasurable]
  exact hh.integral_le

variable {ν : CriticalState} {R T s t C L ε d A Q : ℝ}
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {D I : Finset Site} {v : ↥D → B} {a : ↥I → B}

omit [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B] in
/-- The actual exterior and the windowed exterior may disagree arbitrarily
outside the test box. Their central spin means differ by an arm error. -/
theorem exterior_spin_error
    (hArm : ArmError ν A) (hs : 1 ≤ s) (hv : Signal.Orthogonal v)
    (x : ↥D) (a : ↥I → B) (z : (↥I → Bool) × B) :
    let e := localInclusion x s
    let w := fun j => v (e j)
    let i := localCenter x s
    let P := localInput v a x s
    ((∑ σ, exteriorPrior v (report (inputSignal a) z) σ * DSS.sgn (σ x)) -
      Mixture.mean (gridPrior (localBox x s)) (Signal.linear w (spin id))
        (spin id i) (report P z)) ^ 2 ≤ A * axialCorrelation ν ⌊s⌋₊ := by
  intro e w i P
  have hw : Signal.Orthogonal w := fun _ _ h => hv (e.injective.ne h)
  have he (j : ↥(localBox x s)) (_hj : latticeRadius (j.val - i.val) < ⌊s⌋₊) :
      ((0 : ↥D → ℝ) + field id v (report (inputSignal a) z)) (e j) =
        field id w (report P z) j := by
    rw [zero_add, field_id, field_id, report, report, inner_add_right, inner_add_right]
    exact congrArg (· + ⟪v (e j), z.2⟫) (inner_localInput v a x s j z.1)
  have hb := (localBox_embedding x s).posterior_error (g := 0)
    (r := id) (u := id) (y := report (inputSignal a) z) (z := report P z)
    hArm hs hv hw he
  rw [show localInclusion x s (localCenter x s) = x from rfl] at hb
  exact hb

/-- The local input needs only the deterministic site weights and a
range property. No comparison of the global likelihood to pure noise
is required. -/
theorem exterior_mean_bound (hd : DoseThreshold ν L ε d) (hL : 2 ≤ L)
    (hε : ε ≤ 1) (hsmall : ε ≤ gradientThreshold 2)
    (hA : 0 ≤ A) (hArm : ArmError ν A) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hQ : 0 < Q) (hq : axialCorrelation ν ⌊s⌋₊ ≤ Q * axialCorrelation ν ⌊R⌋₊)
    (hv : Signal.Orthogonal v) (ha : Signal.Orthogonal a)
    (hvis : InteractionRange v a s (L * t))
    (hm : ∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k, ‖a k‖ ^ 2 ≤ d / varianceScale ν t)
    {X : Type*} (r : X → ↥D) (x : X) :
    SquareExpBound (inputLaw a) (fun y => signalMean (exteriorPrior v y) (gridSignal ν R r) x)
      (meanRate Q) (meanCost A) := by
  let P := localInput v a (r x) s
  let i := localCenter (r x) s
  let e := localInclusion (r x) s
  let w := fun j => v (e j)
  have hw : Signal.Orthogonal w := fun _ _ h => hv (e.injective.ne h)
  have hbox := hd.localBox hL hs (r x) w (fun j => hm (e j))
  have hpair := measurePreserving_report (gridPrior I) (inputSignal a) (gridPrior_nonneg I)
  have hnear := measurePreserving_report (gridPrior I) P (gridPrior_nonneg I)
  have hP := isDensity (gridPrior I) P (gridPrior_nonneg I) (gridPrior_sum I)
  have h₂ := hvis.local_moment ha hs ht hd hε hsmall hi (r x)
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
def GridMeans (ν : CriticalState) (C L δ t N : ℝ) : Prop :=
  ∀ {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {D I : Finset Site} {v : ↥D → B} {a : ↥I → B} {R T : ℝ},
    1 ≤ δ * R → 1 ≤ δ * T →
    Signal.Orthogonal v → Signal.Orthogonal a →
    (∀ i, ‖v i‖ ^ 2 ≤ C / varianceScale ν R) →
    (∀ k, ‖a k‖ ^ 2 ≤ C / varianceScale ν T) →
    InteractionRange v a (δ * R) (L * (δ * T)) →
    ∀ {X : Type} (r : X → ↥D) (x : X),
      SquareExpBound (inputLaw a) (fun y => signalMean (exteriorPrior v y) (gridSignal ν R r) x) t N

/-- The choice of localization fraction requires no field limit. -/
theorem exists_grid_means (ν : CriticalState) (hC : 0 < C) (hL : 2 ≤ L) :
    ∃ δ t N : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < t ∧ GridMeans ν C L δ t N := by
  let ε := min 1 (gradientThreshold 2)
  have hε : 0 < ε := lt_min one_pos (gradientThreshold_pos (by norm_num))
  obtain ⟨d, hd, hth⟩ := exists_dose_threshold ν (by linarith : 0 < L) hε
  obtain ⟨θ, hθ, hθ'⟩ := small_relative_weight ν hC hd
  let δ := min 1 θ
  have hδ : 0 < δ := lt_min one_pos hθ
  obtain ⟨_, γ, F, _, _, _, hF, hf, _⟩ := sliding_and_dose ν
  obtain ⟨A, hA, hArm⟩ := exists_arm_error ν
  let Q := F ^ 2 * δ ^ (-(2 * γ))
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨δ, meanRate Q, meanCost A, hδ, min_le_left _ _, meanRate_pos hQ, ?_⟩
  have hlocal (R : ℝ) (hr : 1 ≤ δ * R) :
      C / varianceScale ν R ≤ d / varianceScale ν (δ * R) := by
    have hR := pos_of_mul_pos_right (zero_lt_one.trans_le hr) hδ.le
    exact hθ' _ _ hr (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
  intro B instB innerB measB borB dimB D I v a R T hs ht hv ha hv' ha' hvis X r x
  have hq := axial_window_comparison hF (fun r R hs hr => (hf r R hs hr).1) hδ
    (min_le_left _ _) hs
  exact exterior_mean_bound hth hL (min_le_left _ _) (min_le_right _ _) hA.le hArm hs ht
    hQ hq hv ha hvis (fun j => (hv' j).trans (hlocal R hs))
    (fun j => (ha' j).trans (hlocal T ht)) r x

end UniqueCFT.Overlap
end

