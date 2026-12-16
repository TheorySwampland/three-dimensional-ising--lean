module

public import UniqueCFT.Lattice.Report.Projection.Noise
public import UniqueCFT.Lattice.Report.Projection.Shift

/-! The quotient-valued insertion is locally a bounded linear map
on field L² and is unchanged by integer translations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTModel.Ising3D Coupling Lift QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    (h : Fixed P i μ n hn Δ K) (w : Radial.Weight) (a : P.menu.A)
    {V : Set (Point 2)} {mesh : ℕ → ℝ} {u : Lp ℝ 2 μ.toMeasure}

def value (u : Lp ℝ 2 μ.toMeasure) : Target h w a :=
  observe h w a (bracket w a (posterior μ K u))

set_option synthInstance.maxHeartbeats 100000 in
theorem local_extension (hw : w.value^2*ratio < 1) (hV : Bornology.IsBounded V) :
    ∃ T : Lp ℝ 2 μ.toMeasure →L[ℝ] Target h w a,
      ∀ x ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure, value h w a x = T x := by
  let L := lpMeas ℝ ℝ (localField V) 2 μ.toMeasure
  obtain ⟨B,hB⟩ := physical_uniform h V hV
  obtain ⟨_,_,_,hL⟩ := h.support
  let T : L →ₗ[ℝ] Radial.Space P.menu.A :=
    { toFun := fun x => bracket w a (posterior μ K x.val)
      map_add' := by
        intro x y
        rw [Submodule.coe_add,hB.add x.property y.property hL]
        exact (hB.decay x.property).bracket_add (hB.decay y.property) hw a
      map_smul' := by
        intro c x
        rw [Submodule.coe_smul_of_tower,hB.smul x.property hL,RingHom.id_apply]
        exact (hB.decay x.property).bracket_smul hw a c }
  have ht (x : L) : ‖T x‖ ≤ cost w ratio * B * ‖x‖ := by
    rw [mul_assoc]
    exact (hB.decay x.property).norm_bracket hw a
  have : Fact (localField V ≤ (inferInstance : MeasurableSpace TemperedField)) :=
    ⟨localField_le V⟩
  refine ⟨(observe h w a).comp ((T.mkContinuous _ ht).comp L.orthogonalProjectionOnto),?_⟩
  intro x hx
  have he : L.orthogonalProjectionOnto x = ⟨x,hx⟩ :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hx)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he]
  rfl

theorem value_move (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hV : Bornology.IsBounded V) (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure)
    (z : Site) :
    value h w a (shiftLp hμ (latticePoint 1 z) u) = value h w a u := by
  obtain ⟨_,_,_,hL⟩ := h.support
  rw [value,value,posterior_shift hμ hL (physical_uniform h) hV hu,bracket_shift]

theorem value_local_zero (hw : w.value^2*ratio < 1) (hV : Bornology.IsBounded V)
    (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure)
    (he : ∀ (S : Finset Site) (x : Site → P.menu.A),
      (∫ X, u X * Lift.record K S x X ∂μ.toMeasure) = 0) :
    value h w a u = 0 := by
  obtain ⟨_,hB⟩ := physical_uniform h V hV
  have hp : posterior μ K u = posterior μ K 0 := by
    funext x
    apply tendsto_nhds_unique (hB.limit hu x)
    refine (hB.limit (Submodule.zero_mem _) x).congr fun m => ?_
    obtain ⟨_,_,_,hL⟩ := h.support
    rw [mean_eq hL _ _ (show (0 : Lp ℝ 2 μ.toMeasure) ∈
      lpMeas ℝ ℝ (localField V) 2 μ.toMeasure from Submodule.zero_mem _),
      inner_zero_right,mean,he,zero_div]
  obtain ⟨T,hT⟩ := local_extension h w a hw hV
  rw [value,hp,← value,hT _ (Submodule.zero_mem _),map_zero]

end UniqueCFT.Report.Projection
end
