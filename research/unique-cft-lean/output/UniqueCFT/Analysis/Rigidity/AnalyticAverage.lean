module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! Integration of an analytic germ after a continuous family of
nonexpansive linear substitutions. Integrate the multilinear
coefficients in operator norm and use the same convergence radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open MeasureTheory Filter Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : ℝ → E →L[ℝ] E} {f : E → F}

theorem analytic_average (hf : AnalyticAt ℝ f 0) (ha : Continuous A)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖A t‖ ≤ 1) :
    AnalyticAt ℝ (fun x => ∫ t in (0:ℝ)..1, f (A t x)) 0 := by
  obtain ⟨p,r,hp⟩ := hf
  let G := fun (n : ℕ) t => (p n).compContinuousLinearMap (fun _ => A t)
  have hc (n : ℕ) : Continuous (G n) :=
    ((p n).compContinuousLinearMapLRight (E := fun _ => E)).cont.comp (continuous_pi fun _ => ha)
  have ht (t : ℝ) (h : t ∈ uIoc (0:ℝ) 1) : ‖A t‖ ≤ 1 := by
    rw [uIoc_of_le zero_le_one] at h
    exact hb _ (Ioc_subset_Icc_self h)
  have hu (n : ℕ) (t : ℝ) (h : t ∈ uIoc (0:ℝ) 1) : ‖G n t‖ ≤ ‖p n‖ := by
    refine ((p n).norm_compContinuousLinearMap_le (fun _ => A t)).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ht t h))
  let q : FormalMultilinearSeries ℝ E F := fun n => ∫ t in (0:ℝ)..1, G n t
  have hq (n : ℕ) : ‖q n‖ ≤ ‖p n‖ := by
    simpa only [q,sub_zero,abs_one,mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (hu n)
  refine ⟨q,r,hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hq),hp.r_pos,?_⟩
  intro x hx
  rw [zero_add]
  let U := fun (n : ℕ) (t : ℝ) => G n t (fun _ => x)
  have he (n : ℕ) : q n (fun _ => x) = ∫ t in (0:ℝ)..1, U n t := by
    let L := (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] F)).flipMultilinear (fun _ => x)
    exact (L.intervalIntegral_comp_comm ((hc n).intervalIntegrable 0 1)).symm
  simp_rw [he]
  rw [mem_eball_zero_iff] at hx
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun (n : ℕ) (_ : ℝ) => ‖p n‖*‖x‖^n) ?_ ?_ ?_ ?_ ?_
  · intro n
    let L := (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] F)).flipMultilinear (fun _ => x)
    exact (L.continuous.comp (hc n)).aestronglyMeasurable
  · intro n
    refine .of_forall fun t h => ?_
    refine ((G n t).le_opNorm (fun _ => x)).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hu n t h) (pow_nonneg (norm_nonneg _) _)
  · exact .of_forall fun _ _ => p.summable_norm_mul_pow (hx.trans_le hp.r_le)
  · exact intervalIntegrable_const
  · refine .of_forall fun t h => ?_
    have hle : ‖A t x‖ ≤ ‖x‖ := ((A t).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ht t h))
    have hm : A t x ∈ eball (0:E) r := by
      rw [mem_eball_zero_iff]
      exact (ENNReal.coe_le_coe.mpr (show ‖A t x‖₊ ≤ ‖x‖₊ from hle)).trans_lt hx
    simpa only [zero_add] using! hp.hasSum hm

end UniqueCFT.Rigidity
end
