module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity

/-! The differential of a weighted logarithmic sum keeps the cancellation
of the derivatives in the first variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Finset

theorem log_derivative {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (f : ι → E → ℝ) {x : E} (hd : ∀ i, DifferentiableAt ℝ (f i) x)
    (hn : ∀ i, f i x ≠ 0) (w : ι → ℝ) :
    let F := fun z : E × (ι → ℝ) => ∑ i, z.2 i * Real.log (f i z.1)
    DifferentiableAt ℝ F (x,w) ∧ ‖fderiv ℝ F (x,w)‖ ≤
      ‖∑ i, (w i / f i x) • fderiv ℝ (f i) x‖ + ∑ i, |Real.log (f i x)| := by
  let X := E × (ι → ℝ)
  let P := ContinuousLinearMap.fst ℝ E (ι → ℝ)
  let Q (i : ι) : X →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (ι → ℝ))
  let A := fun i => (w i / f i x) • fderiv ℝ (f i) x
  let B := fun i => Real.log (f i x) • Q i
  have ha (i : ι) : HasFDerivAt (fun z : X => z.2 i * Real.log (f i z.1))
      ((A i).comp P + B i) (x,w) := by
    have h := (Q i).hasFDerivAt (x := (x,w))
    have hl := ((hd i).hasFDerivAt.log (hn i)).comp (x,w) P.hasFDerivAt
    have hm := h.mul hl
    rw [show (Q i (x,w)) • (((f i x)⁻¹ • fderiv ℝ (f i) x).comp P) = (A i).comp P by
      change (w i) • _ = _
      rw [← ContinuousLinearMap.smul_comp,smul_smul,← div_eq_mul_inv]] at hm
    exact hm
  have hs := HasFDerivAt.fun_sum (u := univ) (fun i _ => ha i)
  refine ⟨hs.differentiableAt,?_⟩
  rw [hs.fderiv,sum_add_distrib,show (∑ i, (A i).comp P) = (∑ i, A i).comp P by
    apply ContinuousLinearMap.ext
    intro z
    simp only [sum_apply,ContinuousLinearMap.comp_apply]]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((∑ i, A i).opNorm_comp_le P).trans (mul_le_of_le_one_right
      (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have hq : ‖Q i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    change ‖z.2 i‖ ≤ ‖z‖
    exact (norm_le_pi_norm z.2 i).trans (by rw [Prod.norm_def]; exact le_max_right _ _)
  exact (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hq).trans_eq
    (Real.norm_eq_abs _))

end UniqueCFT.Rigidity.Velocity.LogBound
end
