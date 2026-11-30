module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! Lebesgue differentiation for kernels controlled by ball volume, and the
pointwise Lipschitz limit of equi-Lipschitz regularizations on an open chart. -/

@[expose] public section
namespace NonzeroQFT

open Filter MeasureTheory Set Metric
open scoped Topology NNReal

/-- A mass-one kernel supported on a shrinking ball differentiates a locally
integrable function when its supremum times the ball volume stays bounded. -/
theorem ae_tendsto_integral_ball_kernel
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] [SFinite μ]
    {f : E → ℝ} (hf : LocallyIntegrable f μ)
    {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l (𝓝[>] 0))
    (g : E → ι → E → ℝ) (K : ℝ)
    (hmass : ∀ x i, (∫ y, g x i y ∂μ) = 1)
    (hsupp : ∀ x i, Function.support (g x i) ⊆ closedBall x (r i))
    (hbound : ∀ x i y, |g x i y| ≤ K / μ.real (closedBall x (r i))) :
    ∀ᵐ x ∂μ, Tendsto (fun i => ∫ y, g x i y * f y ∂μ) l (𝓝 (f x)) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hf] with x hx
  exact tendsto_integral_smul_of_tendsto_average_norm_sub K
    ((hx.comp (Besicovitch.tendsto_filterAt μ x)).comp hr)
    (Eventually.of_forall fun i => hf.integrableOn_isCompact (isCompact_closedBall x (r i)))
    (by simpa only [hmass] using (tendsto_const_nhds (x := (1 : ℝ)) (f := l)))
    (Eventually.of_forall (hsupp x)) (Eventually.of_forall (hbound x))

/-- If regularizations converge almost everywhere and eventually have a common
Lipschitz bound on an open chart, they converge everywhere on the chart to
the same Lipschitz representative. The limit at each point is independent
of the chart used to obtain its Lipschitz bound. -/
theorem lipschitzOnWith_limUnder_of_ae_tendsto
    {E ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {l : Filter ι} [l.NeBot]
    {F : ι → E → ℝ} {f : E → ℝ} (hF : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x)))
    {U : Set E} (hU : IsOpen U) {K : ℝ≥0}
    (hK : ∀ᶠ i in l, LipschitzOnWith K (F i) U) :
    LipschitzOnWith K (fun x => limUnder l (fun i => F i x)) U ∧
      ∀ x ∈ U, Tendsto (fun i => F i x) l (𝓝 (limUnder l (fun i => F i x))) := by
  let D := {x | Tendsto (fun i => F i x) l (𝓝 (f x))}
  have hdense : Dense D := μ.dense_of_ae hF
  have hlip : LipschitzOnWith K f (U ∩ D) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact le_of_tendsto (hx.2.dist hy.2) (hK.mono fun _ hi => hi.dist_le_mul _ hx.1 _ hy.1)
  obtain ⟨g, hg, heq⟩ := hlip.extend_real
  have hlim (x : E) (hx : x ∈ U) : Tendsto (fun i => F i x) l (𝓝 (g x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let V := {y : E | (K : ℝ) * dist y x < ε / 3}
    have hV : IsOpen V := isOpen_lt (continuous_const.mul (continuous_id.dist continuous_const))
      continuous_const
    have hxV : x ∈ V := by simp [V, hε]
    obtain ⟨y, ⟨hyU, hyV⟩, hyD⟩ := hdense.inter_open_nonempty (U ∩ V) (hU.inter hV) ⟨x, hx, hxV⟩
    have hy : Tendsto (fun i => F i y) l (𝓝 (g y)) := heq ⟨hyU, hyD⟩ ▸ hyD
    filter_upwards [hK, Metric.tendsto_nhds.mp hy (ε / 3) (by positivity)] with i hi hiy
    have hxy := hi.dist_le_mul x hx y hyU
    rw [dist_comm x y] at hxy
    have hgy := hg.dist_le_mul y x
    have hyV' : (K : ℝ) * dist y x < ε / 3 := hyV
    linarith [dist_triangle (F i x) (F i y) (g x), dist_triangle (F i y) (g y) (g x)]
  have heqlim (x : E) (hx : x ∈ U) : limUnder l (fun i => F i x) = g x :=
    (hlim x hx).limUnder_eq
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [heqlim x hx, heqlim y hy]
    exact hg.dist_le_mul x y
  · intro x hx
    rw [heqlim x hx]
    exact hlim x hx

end NonzeroQFT
