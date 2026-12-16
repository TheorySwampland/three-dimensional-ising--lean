module

public import UniqueCFT.Analysis.Rigidity.Ward.RadialBoundary
public import UniqueCFT.Analysis.Rigidity.Ward.Regulated
public import UniqueCFT.Analysis.Rigidity.Profile.Normal
import Mathlib.Topology.Instances.Matrix

/-! Centering the cutoff flux. The even part of each local kernel
contributes only the scale velocity of its marked position. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Set Metric MeasureTheory
open Profile (Config place extend)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : Position → ℝ} {R ε : ℝ} {F : Position → V}

theorem compact_ring (R : ℝ) : IsCompact {z : Position | ‖z‖ ∈ Icc 1 R} :=
  (isCompact_closedBall (0:Position) R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    fun _ hz => mem_closedBall_zero_iff.mpr hz.2

theorem radial_weight_zero (hχ : Profile.Cutoff χ R) {z : Position}
    (hz : ‖z‖ ∉ Icc 1 R) : fderiv ℝ χ z (-z) = 0 := by
  by_cases hu : ‖z‖ ≤ 1
  · rw [hχ.normal_inside hu,zero_apply]
  have ht : R < ‖z‖ := lt_of_not_ge fun hh => hz ⟨(not_le.mp hu).le,hh⟩
  rw [hχ.normal_outside ht,zero_apply]

theorem radial_weight_integrable (hχ : Profile.Cutoff χ R)
    (hF : ContinuousOn F {z | ‖z‖ ∈ Icc 1 R}) {w : Position → ℝ} (hw : Continuous w) :
    Integrable (fun z => (w z * fderiv ℝ χ z (-z)) • F z) := by
  have he : Continuous (fun z => fderiv ℝ χ z (-z)) :=
    (hχ.smooth.continuous_fderiv (by simp)).clm_apply continuous_id'.neg
  have hi : IntegrableOn (fun z => (w z * fderiv ℝ χ z (-z)) • F z)
      {z | ‖z‖ ∈ Icc 1 R} :=
    ((hw.mul he).continuousOn.smul hF).integrableOn_compact (compact_ring R)
  refine hi.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  rw [radial_weight_zero hχ hz,mul_zero,zero_smul]

theorem radial_integrable (hχ : Profile.Cutoff χ R)
    (hF : ContinuousOn F {z | ‖z‖ ∈ Icc 1 R}) :
    Integrable (fun z => fderiv ℝ χ z (-z) • F z) := by
  simpa only [one_mul] using radial_weight_integrable hχ hF (continuous_const (y := (1:ℝ)))

theorem radial_split (Y : Velocity) (hχ : Profile.Cutoff χ R)
    (hF : ContinuousOn F {z | ‖z‖ ∈ Icc 1 R}) (ε : ℝ) (p : Position) :
    (∫ z, ((Y.scale p - ε * (Y.b ⬝ᵥ z)) * fderiv ℝ χ z (-z)) • F z) =
      Y.scale p • (∫ z, fderiv ℝ χ z (-z) • F z) -
        ε • (∫ z, ((Y.b ⬝ᵥ z) * fderiv ℝ χ z (-z)) • F z) := by
  have ht : Continuous (fun z : Position => Y.b ⬝ᵥ z) :=
    continuous_const.dotProduct continuous_id'
  have hd := radial_weight_integrable hχ hF ht
  simp_rw [sub_mul,sub_smul,mul_assoc ε,← smul_smul (Y.scale p),← smul_smul ε]
  have h₁ : Integrable (fun z => Y.scale p • (fderiv ℝ χ z (-z) • F z)) :=
    (radial_integrable hχ hF).smul (Y.scale p)
  have h₂ : Integrable (fun z => ε • (((Y.b ⬝ᵥ z) * fderiv ℝ χ z (-z)) • F z)) := hd.smul ε
  rw [integral_sub h₁ h₂,integral_smul,integral_smul]

theorem radial_even (Y : Velocity) (hχ : Profile.Cutoff χ R) (hr : RadialTest χ)
    (hF : ContinuousOn F {z | ‖z‖ ∈ Icc 1 R}) (he : ∀ z, F (-z) = F z)
    (ε : ℝ) (p : Position) :
    (∫ z, ((Y.scale p - ε * (Y.b ⬝ᵥ z)) * fderiv ℝ χ z (-z)) • F z) =
      Y.scale p • ∫ z, fderiv ℝ χ z (-z) • F z := by
  have ho := radial_odd_cancel Y hχ hr he 1
  simp only [one_mul] at ho
  rw [radial_split Y hχ hF,ho,smul_zero,sub_zero]

variable {ι E : Type*}

theorem annulusFlux_rewrite (Y : Velocity) (hχ : Profile.Cutoff χ R) (hr : RadialTest χ)
    (hε : 0 < ε) (K : Kernel (Option ι) E V) (w : E) (x : Config ι) (v : ι → E) (i : ι) :
    annulusFlux Y χ ε K w x v i =
      -(ε^3 • ∫ z, ((Y.scale (place x i) - ε * (Y.b ⬝ᵥ z)) * fderiv ℝ χ z (-z)) •
        K (extend x (place x i + ε • z)) (extendSlots v w)) := by
  rw [← radial_boundary Y hχ hr hε (place x i) (fun z => K (extend x z) (extendSlots v w)),
    ← integral_neg,annulusFlux]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [fluxTerm]
  rw [← neg_sub (Y.field (place x i)),smul_neg,map_neg,neg_smul]

end UniqueCFT.Rigidity.Ward
end
