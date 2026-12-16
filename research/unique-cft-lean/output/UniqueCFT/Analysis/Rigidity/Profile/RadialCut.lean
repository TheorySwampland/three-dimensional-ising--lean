module

public import UniqueCFT.Analysis.Rigidity.Profile.Cutoff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A radial smooth cutoff and two uniform translation estimates.
The first difference uses the Lipschitz bound of the cutoff. For the
central second difference apply the same estimate to its derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Real
open scoped ContDiff NNReal

def radialCut (z : Vector) := smoothTransition (4 - ∑ i, (z i)^2)

theorem radialCut_bound (z : Vector) : |radialCut z| ≤ 1 :=
  (abs_of_nonneg (smoothTransition.nonneg _)).trans_le (smoothTransition.le_one _)

theorem radialCut_even (z : Vector) : radialCut (-z) = radialCut z := by
  simp only [radialCut,Pi.neg_apply,neg_sq]

theorem radialCut_cutoff : Cutoff radialCut 2 := by
  refine ⟨one_le_two,smoothTransition.contDiff.comp ?_,?_,?_⟩
  · exact contDiff_const.sub (.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).pow 2)
  · intro z hz
    have h (i : Fin 3) : (z i)^2 ≤ 1 := by
      have he := (norm_le_pi_norm z i).trans hz
      rw [norm_eq_abs] at he
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2
    apply smoothTransition.one_of_one_le
    rw [Fin.sum_univ_three]
    linarith only [h 0,h 1,h 2]
  · intro z hz
    apply smoothTransition.zero_of_nonpos
    by_contra! he
    apply hz.not_ge
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i
    have hi : (z i)^2 ≤ ∑ j, (z j)^2 :=
      Finset.single_le_sum (f := fun j => (z j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_eq_abs, sq_abs]
    linarith only [hi,he]

namespace Cutoff

variable {χ : Vector → ℝ} {r : ℝ}

theorem first_difference (h : Cutoff χ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Vector, |χ (x+y)-χ x| ≤ C*‖y‖ := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.compact h.smooth (by simp)
  refine ⟨C,C.coe_nonneg,fun x y => ?_⟩
  simpa only [dist_eq_norm,Real.norm_eq_abs,add_sub_cancel_left] using hC.dist_le_mul (x+y) x

theorem second_difference (h : Cutoff χ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Vector, |χ (x+y) + χ (x-y) - 2*χ x| ≤ C*‖y‖^2 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ χ) := h.smooth.fderiv_right (by simp)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (h.compact.fderiv ℝ) hd (by simp)
  refine ⟨C,C.coe_nonneg,fun x y => ?_⟩
  let g (z : Vector) := χ (z+y)-χ z
  have hf := h.smooth.differentiable (by simp)
  have hg (z : Vector) : HasFDerivAt g (fderiv ℝ χ (z+y) - fderiv ℝ χ z) z := by
    have hc := (hf (z+y)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const y)
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using!
      hc.sub (hf z).hasFDerivAt
  have hl : LipschitzWith (C*‖y‖₊) g := by
    apply lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun z => (hg z).differentiableAt)
    intro z
    rw [(hg z).fderiv,← NNReal.coe_le_coe]
    simpa only [dist_eq_norm,add_sub_cancel_left,NNReal.coe_mul,coe_nnNorm] using
      hC.dist_le_mul (z+y) z
  have ht := hl.dist_le_mul x (x-y)
  rw [Real.dist_eq,dist_eq_norm,sub_sub_cancel,NNReal.coe_mul,coe_nnNorm] at ht
  unfold g at ht
  rw [sub_add_cancel] at ht
  rw [show χ (x+y) + χ (x-y) - 2*χ x = χ (x+y) - χ x - (χ x - χ (x-y)) by ring,
    pow_two,← mul_assoc]
  exact ht

end Cutoff
end UniqueCFT.Rigidity.Profile
end
