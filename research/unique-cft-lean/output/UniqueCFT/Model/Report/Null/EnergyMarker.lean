module

public import UniqueCFT.Model.Report.Null.PhysicalMark

/-! The physical marking only needs consistent coefficients and a
regular real base. No closure of the span of stationary laws is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

local instance (priority := high) energyMarkTopology (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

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
    (hp : Resampling.RegularEnergy w a q)
    (ht : T.Matches D q) (ho : Odd n)
    (hu : Arc.Posterior.CenterLaw w a q q T)

include hq hp ht ho hu

set_option maxHeartbeats 700000 in
theorem posterior_system_energy :
    ∃ Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A),
      Q.R = Arc.Posterior.reverse w a q T ∧
      LinearMap.range Q.σ = Resampling.extended B w a q ∧
      ContinuousRows Q.R ∧
      ContinuousRows (E := ↥(rapidNull (kernel w (encoded P μ K w a)) a))
        (H := ↥(localized P.menu.A)) Q.σ := by
  have he := hp
  have hc := he.compatible
  have hi := stationary_input hs hk hf
  have hu' : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ hi
  have hv := Arc.Posterior.solved D hu' ht hc ho
  have hR := posterior_small hi hq ht ho hv
  have hK := kernelAt_real h hq
  have hN := rapidNull_closed hμ hcf h hL hr w a
  have hσ := Resampling.continuous_lift B w a q hc (by rw [hK]; exact hN)
  rw [hK] at hσ
  obtain ⟨σ,h₀,h₁,h₂⟩ := hσ
  have hh := hu.cell hv he he ho
  refine ⟨(realMode hμ hcf h hs hk hf hL hr hn d).system
    (Arc.Posterior.reverse w a q T) σ hR h₀ ?_,rfl,h₁.symm,hv.continuous,h₂⟩
  intro x
  rw [← h₁]
  exact hh.extended hv hc ho (h₁.symm ▸ LinearMap.mem_range_self σ x)

set_option maxHeartbeats 700000 in
theorem posterior_marker_energy :
      ∃ Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A),
      Q.R = Arc.Posterior.reverse w a q T ∧
      LinearMap.range Q.σ = Resampling.extended B w a q ∧
      ∃ m : Marker Q, ScalarRead m.L ∧
        ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn d).scalar A).U y) = y  := by
  have hg := realMode_inverse_continuous hμ hcf h hs hk hf hL hr hn d
  obtain ⟨Q,hR,hσ,hc,hj⟩ := posterior_system_energy hμ hcf h hs hk hf hL hr hn d hq hp ht ho hu
  let _ := _root_.UniqueCFT.Radial.finite_level hμ hcf.1 d
  let _ := local_polynormable P.menu.A
  exact ⟨Q,hR,hσ,(Q.regular rfl (radialRead_scalar hμ hcf hL hr a d) hg hc hj).normalized⟩

end UniqueCFT.Report.Null
end

