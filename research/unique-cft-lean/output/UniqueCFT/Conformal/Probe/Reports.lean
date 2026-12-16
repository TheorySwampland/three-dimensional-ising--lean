module

public import UniqueCFT.Conformal.Probe.Grid
public import UniqueCFT.Conformal.Probe.Trim
public import UniqueCFT.Conformal.Probe.Representative
public import UniqueCFT.Lattice.Overlap.Tail
import Mathlib.Tactic.Linarith

/-! Uniform boundary and collision removal for the finite Ising report
arrays. The local range comparison is required only down to a fixed
positive physical scale, chosen before taking the microscopic limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory QFTInfra.Foundation Observation Overlap Set Filter Metric Topology
open Sampling (localVolume)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

universe uB

variable {ν : CriticalState} {C L c K δ γ r A : ℝ}
  {μ : Measure (Point 2)} [IsFiniteMeasure μ]

/-- All data here concern the two actual linear arrays and their site
coordinates. The first array reports the exterior of the model and the
second one supplies the true exterior law. -/
structure Reports {B : Type uB} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {D I : Finset Site} (ν : CriticalState) (C L τ R T : ℝ)
    (μ : Measure (Point 2)) (v : ↥D → B) (a : ↥I → B) (s : Point 2 → ↥D) : Prop where
  model_mesh : 1 ≤ τ * R
  input_mesh : 1 ≤ τ * T
  model : Signal.Orthogonal v
  input : Signal.Orthogonal a
  model_bound : ∀ i, ‖v i‖ ^ 2 ≤ C / varianceScale ν R
  input_bound : ∀ i, ‖a i‖ ^ 2 ≤ C / varianceScale ν T
  range : ∀ u : ℝ, τ ≤ u → u ≤ 1 → InteractionRange v a (u * R) (L * (u * T))
  measurable : Measurable s
  sampling : ∀ᵐ x ∂μ, ‖latticePoint R⁻¹ (s x).val - x‖ ≤ R⁻¹

variable {ι : Type*} {l : Filter ι} {D I : ι → Finset Site}
  {B : ι → Type uB} [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
  {R T : ι → ℝ} {v : ∀ i, ↥(D i) → B i} {a : ∀ i, ↥(I i) → B i}
  {sampler : ∀ i, Point 2 → ↥(D i)}
  (hw : GridWindows.{uB} ν γ C L c K δ)
  (hr : 0 < r) (hr₁ : r ≤ 1) (hsmall : r ≤ δ)
  (hm : μ ≤ localVolume A)
  (hdiam : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ‖y - x‖ ≤ L * r)
  (hrep : ∀ τ : ℝ, 0 < τ → τ ≤ r → ∀ᶠ i in l,
    Reports ν C L τ (R i) (T i) μ (v i) (a i) (sampler i))

include hw hr hr₁ hsmall hm hdiam hrep

theorem report_window : ∀ᶠ i in l, Collision.Window (inputLaw (a i)) (exteriorPrior (v i))
    (gridSignal ν (R i) (sampler i)) γ c K μ r := by
  filter_upwards [hrep r hr le_rfl] with i hi
  exact hw hr hsmall hi.model_mesh hi.input_mesh hi.model hi.input hi.model_bound
    hi.input_bound (hi.range r le_rfl hr₁) (hm.trans Measure.restrict_le_self)
    hi.measurable hi.sampling hdiam

omit hrep in
/-- Small tails at each fixed order, with the physical cutoff chosen
independently of both grids and of the dimension of the report space. -/
theorem report_tails_of_representatives {ξ : ∀ i, (↥(D i) → Bool) → Point 2 → ℝ}
    (hreal : ∀ τ : ℝ, 0 < τ → τ ≤ r → ∀ᶠ i in l,
      ∃ s : Point 2 → ↥(D i), Reports ν C L τ (R i) (T i) μ (v i) (a i) s ∧
        ∀ σ, gridSignal ν (R i) s σ =ᵐ[μ] ξ i σ)
    (hγ : γ < 3 / 4) (hc : 0 < c) (hK : 1 ≤ K)
    (hC : 0 < C) (hL : 4 ≤ L) (hA : 0 ≤ A)
    {U : Set (Point 2)} (hu : IsOpen U) (hμ : ∀ᵐ x ∂μ, x ∈ U) (n : ℕ) :
    SmallTails l (fun i => inputLaw (a i)) μ U
      (fun i => kernel (exteriorPrior (v i)) (ξ i) n) := by
  apply smallTails_of_cuts hu hμ
  · filter_upwards [hreal r hr le_rfl] with i hi
    obtain ⟨s, hj, he⟩ := hi
    have hwin := hw hr hsmall hj.model_mesh hj.input_mesh hj.model hj.input hj.model_bound
      hj.input_bound (hj.range r le_rfl hr₁) (hm.trans Measure.restrict_le_self)
      hj.measurable hj.sampling hdiam
    exact (kernel_memLp (measurable_exteriorPrior (v i)) (exteriorPrior_nonneg (v i))
      (exteriorPrior_sum (v i)) (measurable_gridSignal ν (R i) hj.measurable) hwin n).ae_eq
        (kernel_congr he _ _ _)
  · intro ε hε
    obtain ⟨τ, η, hτ, hτ', hη, ht⟩ :=
      hw.boundary_cutoff hC (by linarith) hc hK hr hr₁ hsmall hm hdiam n hε
    refine ⟨η, hη, ?_⟩
    intro S hS hs
    filter_upwards [hreal τ hτ hτ'] with i hrep'
    obtain ⟨s, hi, he⟩ := hrep'
    rw [← setIntegral_kernel_sq_congr he]
    exact ht hi.model_mesh hi.input_mesh hi.model hi.input hi.model_bound hi.input_bound
      hi.range hi.measurable hi.sampling S hS hs
  · intro ε hε
    have hl := (tendsto_collisionCost hγ n A K c).eventually_le_const hε
    obtain ⟨d, hd, hδ⟩ := Metric.mem_nhds_iff.mp hl
    refine ⟨min (d / 2) r, lt_min (half_pos hd) hr, ?_⟩
    intro b hb hb'
    obtain ⟨hbd, hbr⟩ := le_min_iff.mp hb'
    have hu' : collisionCost n A K c γ b ≤ ε :=
      hδ (mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hb]; linarith))
    have hspace : ∀ᵐ x ∂μ, ‖x‖ ≤ A := by
      filter_upwards [ae_mono hm (ae_restrict_mem measurableSet_closedBall)] with x hx
      simpa only [mem_closedBall, dist_zero_right] using hx
    filter_upwards [hreal b hb hbr] with i hrep'
    obtain ⟨s, hi, he⟩ := hrep'
    rw [← setIntegral_kernel_sq_congr he]
    refine (hw.collision hγ hc hK hL hb hbr hsmall hr₁ hi.model_mesh hi.input_mesh
      hi.model hi.input hi.model_bound hi.input_bound ?_ (hm.trans Measure.restrict_le_self)
      hi.measurable hi.sampling hA hspace hdiam n).trans hu'
    exact fun z hz hz' => hi.range z hz (hz'.trans hr₁)

theorem report_tails (hγ : γ < 3 / 4) (hc : 0 < c) (hK : 1 ≤ K)
    (hC : 0 < C) (hL : 4 ≤ L) (hA : 0 ≤ A)
    {U : Set (Point 2)} (hu : IsOpen U) (hμ : ∀ᵐ x ∂μ, x ∈ U) (n : ℕ) :
    SmallTails l (fun i => inputLaw (a i)) μ U
      (fun i => kernel (exteriorPrior (v i)) (gridSignal ν (R i) (sampler i)) n) :=
  report_tails_of_representatives hw hr hr₁ hsmall hm hdiam
    (fun τ hτ hτ' => (hrep τ hτ hτ').mono fun i hi =>
      ⟨sampler i, hi, fun _ => EventuallyEq.rfl⟩) hγ hc hK hC hL hA hu hμ n

end UniqueCFT.Probe
end
