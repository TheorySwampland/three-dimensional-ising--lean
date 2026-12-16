module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogDual
public import UniqueCFT.Analysis.Rigidity.Velocity.LogLift
public import UniqueCFT.Analysis.Rigidity.Velocity.LogBound
public import UniqueCFT.Analysis.Rigidity.Velocity.LogGradient
public import UniqueCFT.Analysis.Rigidity.Velocity.LogDerivative

/-! A common tangent for logarithmic motion of an arbitrary finite
family of real analytic germs. The bound is independent of all
relative scales of the probes, including zero coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Filter Metric
open scoped Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]

theorem tangent (f : ι → E → ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ C ≥ (1:ℝ), ∀ᶠ x in 𝓝 (0:E), (∀ i, f i x ≠ 0) →
      ∃ v : E, ∀ i, |fderiv ℝ (f i) x v / f i x - Real.log (f i x)| ≤ C := by
  have he : ∀ᶠ x in 𝓝 (0:E), ∀ i, AnalyticAt ℝ (f i) x :=
    eventually_all.mpr fun i => (hf i).eventually_analyticAt
  obtain ⟨r,hr,ha⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  have hK := compact_box (E := E) (ι := ι) r
  obtain ⟨hψ,ho,hd,hG⟩ := bounds f hr fun i x hx => ha hx i
  obtain ⟨C,hC⟩ := bound _ hK _ _ hψ.continuousOn ho hd hG (gradient _ hK _ hψ)
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  filter_upwards [constraint_pos f hr] with x hx hn
  apply dual (fun i => fderiv ℝ (f i) x) (fun i => f i x)
    (zero_le_one.trans (le_max_left _ _))
  intro w hw h
  obtain ⟨hs,hp⟩ := hx w hw hn h
  exact (hC (x,w) hs hp).trans (le_max_right _ _)

theorem tangent_closed (E ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] : CompleteTangent E ι :=
  complete_of_tangent tangent

end UniqueCFT.Rigidity.Velocity.LogBound
end
