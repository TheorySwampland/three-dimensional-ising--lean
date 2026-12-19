module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryIntegral
public import QFTModel.Ising3D.Definition

/-! Integrate compact families of Schwartz representatives over the
whole configuration space by finite families of linear observations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Word

open Filter MeasureTheory QFTInfra.Foundation
open Set
open scoped ENNReal

variable {n : ℕ} {E : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E]

/-- A single representative integrates every continuous scalar observation.
This also covers the zero-particle configuration. -/
theorem exists_integral {F : Config 2 n → E} (hc : Continuous F) (hs : HasCompactSupport F) :
    ∃ v : E, ∀ L : E →L[ℂ] ℂ, L v = ∫ x, L (F x) := by
  classical
  let S := tsupport F
  have hS : IsCompact S := hs
  have hzero (L : E →L[ℂ] ℂ) : (∫ x in S, L (F x)) = ∫ x, L (F x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
  by_cases hz : volume S = 0
  · exact ⟨0, fun L => by rw [← hzero L, map_zero, setIntegral_measure_zero _ hz]⟩
  have hf := hS.measure_lt_top (μ := volume)
  let K := closure (convexHull ℝ (F '' S))
  have hK : IsCompact K :=
    (hS.image hc).totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure
  have hconv : Convex ℝ K := (convex_convexHull ℝ _).closure
  let P (L : E →L[ℂ] ℂ) := {v : E | L v = ⨍ x in S, L (F x)}
  have hfinite (A : Finset (E →L[ℂ] ℂ)) : (K ∩ ⋂ L ∈ A, P L).Nonempty := by
    let J : E →L[ℝ] (↥A → ℂ) :=
      ContinuousLinearMap.pi fun L : ↥A => L.val.restrictScalars ℝ
    have hJ : Continuous (fun x => J (F x)) := J.continuous.comp hc
    have hi : IntegrableOn (fun x => J (F x)) S := hJ.continuousOn.integrableOn_compact hS
    have hin : ∀ᵐ x ∂volume.restrict S, J (F x) ∈ J '' K := by
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      exact ⟨_, subset_closure (subset_convexHull ℝ _ ⟨x, hx, rfl⟩), rfl⟩
    obtain ⟨v, hv, he⟩ := (hconv.linear_image J.toLinearMap).set_average_mem
      (hK.image J.continuous).isClosed hz hf.ne hin hi
    refine ⟨v, hv, mem_iInter₂.mpr fun L hL => ?_⟩
    let Q : (↥A → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj ⟨L, hL⟩
    change Q (J v) = ⨍ x in S, Q (J (F x))
    change J v = _ at he
    rw [he, setAverage_eq, map_smul, ← Q.integral_comp_comm hi, setAverage_eq]
  obtain ⟨v, _, hv⟩ := hK.inter_iInter_nonempty P
    (fun L => isClosed_eq L.continuous continuous_const) hfinite
  refine ⟨volume.real S • v, fun L => ?_⟩
  have he : L v = ⨍ x in S, L (F x) := mem_iInter.mp hv L
  change L.restrictScalars ℝ (volume.real S • v) = _
  rw [map_smul]
  change volume.real S • L v = _
  rw [he, setAverage_eq, smul_inv_smul₀, hzero]
  exact (ENNReal.toReal_pos hz hf.ne).ne'


#check @exists_integral
#print axioms exists_integral

end StressTensor.IsingIII.QuarterTurn.Word
end
