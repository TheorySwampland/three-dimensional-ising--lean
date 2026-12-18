module

public import StressTensor.KernelScale.Basic
public import UniqueCFT.Lattice.Transfer.Realization
public import UniqueCFT.Entropy.Kosaki.GermRegion
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import UniqueCFT.Limit.TestChange
import UniqueCFT.Field.Scale

/-! A change of magnetic units is an isometric equivalence of the entire
sample L² spaces. It intertwines all regional projections simultaneously.
This lets a variance-probe realization serve the prescribed field witness. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation Submodule
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField measurable_eval measurable_localField pullback_local)
open UniqueCFT.Entropy.Kosaki (GermLimit)
open UniqueCFT.Transfer (Realization exists_realization)
open scoped Topology

variable {μ η : FieldLaw} {c : ℝ} (hc : 0 < c) (he : η = μ.map (fun ω => c • ω))

include he in
theorem multiply_preserving :
    MeasurePreserving (fun ω : TemperedField => c • ω) μ.toMeasure η.toMeasure :=
  ⟨(continuous_const_smul _).measurable, by rw [he, ProbabilityMeasure.toMeasure_map]⟩

include hc he in
theorem divide_preserving :
    MeasurePreserving (fun ω : TemperedField => c⁻¹ • ω) η.toMeasure μ.toMeasure := by
  refine ⟨(continuous_const_smul _).measurable, ?_⟩
  rw [← (multiply_preserving he).map_eq, Measure.map_map
    (continuous_const_smul _).measurable (multiply_preserving he).measurable]
  simp only [Function.comp_def, inv_smul_smul₀ hc.ne']
  exact Measure.map_id

theorem local_multiplier (U : Set (Point 2)) (d : ℝ) :
    Measurable[localField U, localField U] (fun ω : TemperedField => d • ω) := by
  let _ : MeasurableSpace TemperedField := localField U
  refine measurable_localField fun f hf hu => ?_
  exact (measurable_eval hf hu).const_smul d

/-- A fixed physical reading `u` becomes the reading `ω ↦ u (ω / c)`
when the field variable is expressed in units multiplied by `c`. -/
def change : Lp ℝ 2 μ.toMeasure ≃ₗᵢ[ℝ] Lp ℝ 2 η.toMeasure where
  toFun := Lp.compMeasurePreserving _ (divide_preserving hc he)
  invFun := Lp.compMeasurePreserving _ (multiply_preserving he)
  left_inv u := by
    apply Lp.ext
    refine ((Lp.coeFn_compMeasurePreserving _ (multiply_preserving he)).trans
      ((multiply_preserving he).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u (divide_preserving hc he)))).trans ?_
    exact Eventually.of_forall fun ω => congrArg u (inv_smul_smul₀ hc.ne' ω)
  right_inv u := by
    apply Lp.ext
    refine ((Lp.coeFn_compMeasurePreserving _ (divide_preserving hc he)).trans
      ((divide_preserving hc he).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u (multiply_preserving he)))).trans ?_
    exact Eventually.of_forall fun ω => congrArg u (smul_inv_smul₀ hc.ne' ω)
  map_add' := map_add (Lp.compMeasurePreserving _ (divide_preserving hc he))
  map_smul' := map_smul (Lp.compMeasurePreservingₗᵢ ℝ _ (divide_preserving hc he))
  norm_map' u := Lp.norm_compMeasurePreserving u _

theorem change_ae (u : Lp ℝ 2 μ.toMeasure) :
    change hc he u =ᵐ[η.toMeasure] (fun ω => u (c⁻¹ • ω)) :=
  Lp.coeFn_compMeasurePreserving u (divide_preserving hc he)

theorem change_symm_ae (u : Lp ℝ 2 η.toMeasure) :
    (change hc he).symm u =ᵐ[μ.toMeasure] (fun ω => u (c • ω)) :=
  Lp.coeFn_compMeasurePreserving u (multiply_preserving he)

theorem change_mem {U : Set (Point 2)} {v : Lp ℝ 2 μ.toMeasure} (hv : v ∈ space μ U) :
    change hc he v ∈ space η U :=
  pullback_local (divide_preserving hc he) (local_multiplier U _) hv

theorem change_symm_mem {U : Set (Point 2)} {v : Lp ℝ 2 η.toMeasure} (hv : v ∈ space η U) :
    (change hc he).symm v ∈ space μ U :=
  pullback_local (multiply_preserving he) (local_multiplier U _) hv

theorem change_projection (U : Set (Point 2)) (u : Lp ℝ 2 μ.toMeasure) :
    change hc he ((space μ U).starProjection u) =
      (space η U).starProjection (change hc he u) := by
  symm
  refine eq_starProjection_of_mem_of_inner_eq_zero
    (change_mem hc he ((space μ U).starProjection_apply_mem _)) ?_
  intro y hy
  have hh := starProjection_inner_eq_zero u _ (change_symm_mem hc he hy)
  rw [← (change hc he).inner_map_map, map_sub, LinearIsometryEquiv.apply_symm_apply] at hh
  exact hh

/-- Keep the full lattice realization and change only its limiting
embedding by precomposing with the exact isometric change of units. -/
theorem change_germ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : Lp ℝ 2 η.toMeasure →ₗᵢ[ℝ] H} {Q : ℕ → Submodule ℝ H}
    [∀ n, (Q n).HasOrthogonalProjection] {U : Set (Point 2)}
    (h : GermLimit J (space η U) Q) :
    GermLimit (J.comp (change hc he).toLinearIsometry) (space μ U) Q := by
  intro u x hu
  have ht := h (u := u) (x := change hc he x) hu
  rw [← change_projection hc he U] at ht
  exact ht

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2} {Δ : ℝ}

/-- The unit conversion is fixed before the mesh is chosen. Every
vanishing mesh therefore admits a realization of the same rescaled law. -/
theorem realization_in_probe (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun a => (z a : ℝ) * normalization ν p a) (𝓝[>] 0) (𝓝 c⁻¹) ∧
      IsScaleCovariant (μ.map (fun ω => c • ω)) Δ ∧
      IsFullScalingLimit ν p (μ.map (fun ω => c • ω)) ∧
      ∀ a : ℕ → ℝ, IsVanishingMesh a → ∃ s : ℕ → ℕ,
        StrictMono s ∧ Nonempty (Realization ν p (a ∘ s) (μ.map (fun ω => c • ω))) := by
  obtain ⟨hp, ht⟩ := UniqueCFT.full_weak_limit_scale h.1.1 h.2.1.nonzero p
  have hl := UniqueCFT.full_scaling_limit_of_weak h.1.1 h.2.1.nonzero p
  refine ⟨_, inv_pos.mpr hp, ?_, UniqueCFT.scale_covariant_rescale h.2.2.1.1 _,
    hl, fun a ha => exists_realization (ν := ν) (hl.isSubsequentialScalingLimit ha)⟩
  rwa [inv_inv]

end StressTensor.KernelScale
end
