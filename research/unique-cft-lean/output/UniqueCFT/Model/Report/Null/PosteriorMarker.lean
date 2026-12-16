module

public import UniqueCFT.Model.Report.Null.PosteriorSystem
public import UniqueCFT.Model.Report.Null.ReadContinuous
public import UniqueCFT.Lattice.Report.Null.Continuous
public import UniqueCFT.Lattice.Report.Null.Normalize

/-! At each physical level the actual finite coefficient posterior
and the full invisible subspace give a system with continuous rows.
The closedness required by the rapid lift follows from the radial
readouts of the physical state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

local instance (priority := high) posteriorMarkerTopology (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

variable [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n) (d : ℝ)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
      (Submodule.span ℝ (P.states w a)).topologicalClosure)
    (ht : T.Matches D q) (ho : Odd n)
    (hu : Arc.Posterior.CenterLaw w a q q T)

include hq hp ht ho hu

theorem posterior_system :
    ∃ Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A),
      Q.R = Arc.Posterior.reverse w a q T ∧
      LinearMap.range Q.σ = Resampling.extended B w a q ∧
      ContinuousRows Q.R ∧
      ContinuousRows (E := ↥(rapidNull (kernel w (encoded P μ K w a)) a))
        (H := ↥(localized P.menu.A)) Q.σ :=
  posterior_system_of_closed hμ hcf h hs hk hf hL hr hn d hq hp ht ho hu
    (rapidNull_closed hμ hcf h hL hr w a)

set_option maxHeartbeats 650000 in
theorem posterior_marker_of_continuous
    (hg : Continuous (realMode hμ hcf h hs hk hf hL hr hn d).G) :
    ∃ Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A),
      Q.R = Arc.Posterior.reverse w a q T ∧
      LinearMap.range Q.σ = Resampling.extended B w a q ∧
      ∃ m : Marker Q, ScalarRead m.L ∧
        ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn d).scalar A).U y) = y := by
  obtain ⟨Q,hR,hσ,hc,hj⟩ := posterior_system hμ hcf h hs hk hf hL hr hn d hq hp ht ho hu
  let _ := _root_.UniqueCFT.Radial.finite_level hμ hcf.1 d
  let _ := local_polynormable P.menu.A
  exact ⟨Q,hR,hσ,(Q.regular rfl (radialRead_scalar hμ hcf hL hr a d) hg hc hj).normalized⟩

end UniqueCFT.Report.Null
end

