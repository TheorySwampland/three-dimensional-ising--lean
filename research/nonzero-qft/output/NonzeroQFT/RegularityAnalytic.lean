module

public import NonzeroQFT.RegularityCutChart
public import NonzeroQFT.RegularitySine
public import NonzeroQFT.RegularityFourierBound
public import NonzeroQFT.RegularityAnalyticPullback
public import NonzeroQFT.RegularityTorus

/-! Joint real analyticity of the measured moment density on the open ordered locus. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Set Metric Filter OsterwalderSchraderAxiom
open scoped Topology

/-- A common bound on one complex disk for each real coordinate section suffices for
joint real analyticity. Periodic sine coordinates give uniform exponential decay of each
Fourier coefficient in each frequency, and hence a convergent joint analytic extension. -/
theorem analyticAt_of_bounded_coordinate_sections {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hf : ContinuousOn f (closedBall 0 r))
    (hsec : ∀ i (u : ι → ℝ), ‖u‖ ≤ r → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 (2*r)) ∧ (∀ z ∈ ball 0 (2*r), ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, |t| ≤ r → G t = (f (Function.update u i t) : ℂ)) : AnalyticAt ℝ f 0 := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    have he : f = fun _ => f 0 := funext fun a => congrArg f (Subsingleton.elim a 0)
    rw [he]
    exact analyticAt_const
  | inr hi =>
    obtain ⟨c,hc,γ,hγ,q,hq,hstrip⟩ := exists_periodic_sine_sections hr hf hsec
    let g := 2 * Real.pi * (γ / 2)
    have hg : 0 < g := by dsimp [g]; positivity
    have hcoeff (k : ι → ℤ) (i : ι) :
        ‖UnitAddTorus.mFourierCoeff q k‖ ≤ B * Real.exp (-g * |(k i : ℝ)|) := by
      simpa only [g, neg_mul] using norm_mFourierCoeff_le_of_strip q.continuous
        (half_pos hγ) (half_lt_self hγ) k i (hstrip i)
    obtain ⟨G,hG,hreal⟩ := exists_analyticAt_of_mFourierCoeff_le q hg hB hcoeff
    apply analyticAt_of_sine_trace hc hG
    exact Eventually.of_forall fun u => (hreal u).trans (hq u)

/-- At every configuration whose three coordinate projections distinguish all labels,
the actual tangent's canonically differentiated joint moment measure is jointly real
analytic in all three coordinates of every label. -/
theorem IsProbeTangent.analyticAt_mollifiedDensity {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : DistinctAxisProjections x) :
    AnalyticAt ℝ (mollifiedDensity μ n) x := by
  obtain ⟨rank,r,hr,B,hB,hcont,hsec⟩ := ht.exists_mollifiedDensity_cut_chart hx
  exact analyticAt_of_cutIncrementEquiv rank (analyticAt_of_bounded_coordinate_sections hr hB hcont hsec)

/-- The ordered Borel kernel representing every common joint distribution is
analytic on an open set of full configuration-space Lebesgue measure. -/
theorem IsProbeTangent.analyticAt_orderedMollifiedDensity {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : DistinctAxisProjections x) :
    AnalyticAt ℝ (orderedMollifiedDensity μ n) x := by
  apply (ht.analyticAt_mollifiedDensity hx).congr
  filter_upwards [(isOpen_distinctAxisProjections n).mem_nhds hx] with y hy
  exact (indicator_of_mem (s := {x | DistinctAxisProjections x}) hy _).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
