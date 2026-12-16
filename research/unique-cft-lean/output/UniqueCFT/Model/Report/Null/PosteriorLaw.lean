module

public import UniqueCFT.Model.Report.Null.StationaryLaw
public import UniqueCFT.Model.Report.Null.PhysicalMark
public import UniqueCFT.Model.Report.Spatial.Section
public import UniqueCFT.Lattice.Report.Arc.CubeSymmetry
public import UniqueCFT.Lattice.Report.Arc.PosteriorUnit

/-! A stationary functional on every actual fixed coefficient chart.
The projection onto the constant level, its parity and all finite
resampling equations come from the same deformed posterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

theorem posterior_stationary (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
      (Submodule.span ℝ (P.states w a)).topologicalClosure)
    (ho : Odd n) (hu : Arc.Posterior.CenterLaw w a q q (Arc.report B D q))
    (M : MenuAction Cube.action P.menu)
    (hneg : (Cube.action.relabel M.act Cube.negative).SymmetricRing w q) :
    ∃ ℓ : Arc.Local A P.menu.A →ₗ[A] A,
      StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q))
        P.menu.flip (M.act Cube.negative) ℓ := by
  obtain ⟨Q,hR,hσ,m,hl,hm⟩ :=
    posterior_marker hμ hcf h hs hk hf hL hr hn 0 hq hp (Arc.report_matches B D q) ho hu
  have hc := Resampling.regularEnergy_of_span w a q hp
  have hi : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have hv := Arc.Posterior.solved_report D hi hc.compatible ho
  have hS := hv.quotient_spin ho hσ hR hp
  have hI := hv.quotient_negative ho hσ hR hp M hneg
  have he := M.central_invariant hs hk hf ho
  rw [← hR]
  refine stationary_of_vacuum hμ hcf h hs hk hf hL hr hn m hl hm hσ hp he
    (fun i x => ?_) hS hI (M.flip _) ?_
  · rw [hR,hv.shift hc ho,sub_self]
    exact Submodule.zero_mem _
  rw [hR]
  exact hv.reverse_unit

end UniqueCFT.Report.Null
end
