module

public import UniqueCFT.Model.Report.Null.RealMarker
public import UniqueCFT.Model.Report.Projection.CenterMotion
public import UniqueCFT.Model.Report.Null.PhysicalMark
public import UniqueCFT.Model.Report.Spatial.Relabel
public import UniqueCFT.Lattice.Report.Arc.PosteriorLimit
public import UniqueCFT.Lattice.Report.Spatial.CubeAction

/-! The real stationary code has all the cubic symmetries, including
when the anchor is moved by the alphabet action. The real posterior realizes
the normalized level-three marker, whose scalar coordinate is translation invariant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level symmetricProjection)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

local instance (priority := high) realShiftTopology (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)

    (M : MenuAction Cube.action P.menu) (ho : Odd n)

omit [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A] in
include hs hk hf ho in
theorem real_code_symmetric (g) :
    (Cube.action.relabel M.act g).Symmetric w (encoded P μ K w a) := by
  have he := (hs.realized hk).encoded_spec w a
  apply (Cube.action.relabel M.act g).symmetric_of_mass he
  intro y j
  obtain ⟨s,hs'⟩ := hs.sample
  have hi := (M.symmetric g).fixed ho hs hk hf
  have hp := (Cube.action.motion g).rigid.preserving hs'.field
  rw [Cube.action.relabel_table,Projection.mass,Projection.mass,
    ← hp.integral_comp' (Lift.record K (box j) (Cube.action.transport M.act g y))]
  exact integral_congr_ae (Cube.action.record_motion hs'.field M.act g hi y j)

private theorem coeff_span {A : Type} [CommRing A] [Algebra ℝ A]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} (hx : x ∈ S) (l : A →ₗ[ℝ] ℝ) :
    coefficient l ((1:A) ⊗ₜ[ℝ] x) ∈ (Submodule.span ℝ S).topologicalClosure := by
  rw [coefficient_tmul]
  exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span hx))

include h hs hk hf hn ho in
private theorem real_pins {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (B : Base A) (hB : B.order = 1) {q : A ⊗[ℝ] Space P.menu.A}
    (hu : Resampling.realPart B q = encoded P μ K w a)
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
      (Submodule.span ℝ (P.states w a)).topologicalClosure) :
    ∃ Q : System B ((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A),
      Q.R = Arc.Posterior.reverse w a q (Arc.report B D q) ∧
      LinearMap.range Q.σ = Resampling.extended B w a q ∧
      ∃ m : Marker Q, ScalarRead m.L ∧
        ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A).U y) = y := by
  have hi : Resampling.realPart B q ∈ D.inputs :=
    hu.symm ▸ stationary_input hs hk hf
  have hc := (Resampling.regularEnergy_of_span w a q hp).compatible
  have hv := Arc.Posterior.solved_report D hi hc ho
  have hR := posterior_small (stationary_input hs hk hf) hu (Arc.report_matches B D q) ho hv
  have hK := kernelAt_real h hu
  have hN := rapidNull_closed hμ hcf h hL hr w a
  have hσ := Resampling.continuous_lift B w a q hc (by rw [hK]; exact hN)
  rw [hK] at hσ
  obtain ⟨σ,h₀,h₁,h₂⟩ := hσ
  let J := realMode hμ hcf h hs hk hf hL hr hn 3
  have ht : ∀ x, Arc.Posterior.reverse w a q (Arc.report B D q) (σ x) ∈ LinearMap.range σ := by
    rw [←hB] at hR h₀
    have he : σ = (rapidNull (kernel w (encoded P μ K w a)) a).subtype.baseChange A :=
      sub_eq_zero.mp h₀.order_eq_zero
    have hF : Arc.Posterior.reverse w a q (Arc.report B D q) =
        (coarse (stationary_input hs hk hf)).baseChange A := sub_eq_zero.mp hR.order_eq_zero
    rw [he,hF]
    exact real_invisible hμ hcf h hs hk hf hL hr hn 3 A
  let Q := J.system (Arc.Posterior.reverse w a q (Arc.report B D q)) σ hR h₀ ht
  let _ := _root_.UniqueCFT.Radial.finite_level hμ hcf.1 3
  let _ := local_polynormable P.menu.A
  exact ⟨Q,rfl,h₁.symm,(Q.regular rfl (radialRead_scalar hμ hcf hL hr a 3)
    (realMode_inverse_continuous hμ hcf h hs hk hf hL hr hn 3) hv.continuous h₂).normalized⟩

include h hs hk hf hn ho in
theorem real_posterior_marker :
    let B := Resampling.ground
    let q := (1:ℝ) ⊗ₜ[ℝ] encoded P μ K w a
    ∃ Q : System B ((realMode hμ hcf h hs hk hf hL hr hn 3).scalar ℝ),
      Q.R = Arc.Posterior.reverse w a q (Arc.report B D q) ∧
      LinearMap.range Q.σ = Resampling.extended B w a q ∧
      ∃ m : Marker Q, ScalarRead (A := ℝ) (E := ↥(localized P.menu.A))
        (H := ↥(level hcf.1 3)) m.L ∧
        ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn 3).scalar ℝ).U y) = y := by
  intro B q
  have hu : Resampling.realPart B q = encoded P μ K w a := by simp [Resampling.realPart,q]
  exact real_pins hμ hcf h hs hk hf hL hr hn ho B rfl hu
    (coeff_span (A := ℝ) (h.realized.encoded_spec w a).mem)

omit [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A] in
theorem real_projected_shift (i : Site) (f : ↥(localized P.menu.A)) :
    symmetricProjection hμ hcf 3 (radialRead hμ hcf hL hr a 3 (shiftMap P.menu.A i f)) =
      symmetricProjection hμ hcf 3 (radialRead hμ hcf hL hr a 3 f) :=
  Projection.center_translation hμ hcf hL hr a i f

end UniqueCFT.Report.Null
end
