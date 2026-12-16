module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.TotallyBounded
public import OSReconstruction.SCV.SchwartzComplete

/-! Integration of compactly supported continuous curves in a complete
locally convex space. Finite collections of scalar observables admit a
common average by convexity. Compactness supplies one vector working
for every continuous linear functional simultaneously. In particular
Schwartz tests can be integrated before applying a distribution. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set
open scoped ENNReal

variable {E : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E]

theorem exists_compact_integral {F : ℝ → E} (hc : Continuous F) (hs : HasCompactSupport F) :
    ∃ v : E, ∀ L : E →L[ℂ] ℂ, L v = ∫ t : ℝ, L (F t) := by
  classical
  let S := tsupport F
  have hS : IsCompact S := hs
  have hzero (L : E →L[ℂ] ℂ) :
      (∫ t in S, L (F t)) = ∫ t : ℝ, L (F t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      by rw [image_eq_zero_of_notMem_tsupport ht, map_zero]
  by_cases hs₀ : volume S = 0
  · exact ⟨0, fun L => by rw [← hzero L, map_zero, setIntegral_measure_zero _ hs₀]⟩
  have hf := hS.measure_lt_top (μ := volume)
  let K := closure (convexHull ℝ (F '' S))
  have hk : IsCompact K :=
    (hS.image hc).totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure
  have hv : Convex ℝ K := (convex_convexHull ℝ _).closure
  let P (L : E →L[ℂ] ℂ) := {x : E | L x = ⨍ t in S, L (F t)}
  have hn (A : Finset (E →L[ℂ] ℂ)) : (K ∩ ⋂ L ∈ A, P L).Nonempty := by
    let J : E →L[ℝ] (↥A → ℂ) :=
      ContinuousLinearMap.pi fun L : ↥A => L.val.restrictScalars ℝ
    have hcJ : Continuous (fun t => J (F t)) := J.continuous.comp hc
    have hi : IntegrableOn (fun t => J (F t)) S :=
      hcJ.continuousOn.integrableOn_compact hS
    have hin : ∀ᵐ t ∂volume.restrict S, J (F t) ∈ J '' K := by
      filter_upwards [ae_restrict_mem hS.measurableSet] with t ht
      exact ⟨_, subset_closure (subset_convexHull ℝ _ ⟨t,ht,rfl⟩), rfl⟩
    obtain ⟨x,hx,he⟩ := (hv.linear_image J.toLinearMap).set_average_mem
      (hk.image J.continuous).isClosed hs₀ hf.ne hin hi
    refine ⟨x,hx,mem_iInter₂.mpr fun L hL => ?_⟩
    let Q : (↥A → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj ⟨L,hL⟩
    change Q (J x) = ⨍ t in S, Q (J (F t))
    change J x = _ at he
    rw [he, setAverage_eq, map_smul, ← Q.integral_comp_comm hi, setAverage_eq]
  obtain ⟨x,_,hx⟩ := hk.inter_iInter_nonempty P
    (fun L => isClosed_eq L.continuous continuous_const) hn
  refine ⟨volume.real S • x, fun L => ?_⟩
  have hL : L x = ⨍ t in S, L (F t) := mem_iInter.mp hx L
  change L.restrictScalars ℝ (volume.real S • x) = _
  rw [map_smul]
  change volume.real S • L x = _
  rw [hL, setAverage_eq, smul_inv_smul₀, hzero]
  exact (ENNReal.toReal_pos hs₀ hf.ne).ne'

end UniqueCFT.GNS.Spectrum.Wick
end
