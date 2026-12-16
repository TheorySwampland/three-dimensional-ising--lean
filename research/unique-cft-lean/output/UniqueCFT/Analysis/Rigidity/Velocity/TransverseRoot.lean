module

public import UniqueCFT.Analysis.Rigidity.RealPreparation.Nearest
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ratio of a polynomial to its derivative detects small
distances to its complex zeros. This estimate keeps multiplicities
and uses no separation assumption on distinct zeros. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.RealPreparation

open Polynomial Finset

variable {m : ℕ} {p : ℝ[X]} {r : Fin m → ℂ}

theorem RootList.derivative_sum (h : RootList p r) (t : ℝ) :
    ((p.derivative.eval t : ℝ) : ℂ) = ∑ i, ∏ j ∈ univ.erase i, ((t:ℂ)-r j) := by
  have he : (fun x : ℝ => ((p.eval x : ℝ) : ℂ)) = fun x : ℝ => ∏ j, ((x:ℂ)-r j) := by
    funext x
    have hh := h.aeval_eq (algebraMap ℝ ℂ x)
    rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hh
    exact hh
  have hd : HasDerivAt (fun x : ℝ => ((p.eval x : ℝ) : ℂ)) ((p.derivative.eval t : ℝ) : ℂ) t :=
    (p.hasDerivAt t).ofReal_comp
  rw [he] at hd
  have hf (j : Fin m) (_ : j ∈ univ) : HasDerivAt (fun x : ℝ => (x:ℂ)-r j) 1 t := by
    simpa only [Complex.ofReal_one] using ((hasDerivAt_id' t).ofReal_comp.sub_const (r j))
  exact hd.unique (by simpa only [smul_eq_mul,mul_one] using HasDerivAt.fun_finsetProd hf)

theorem RootList.derivative_bound (h : RootList p r) {t a : ℝ} (ha : 0 ≤ a)
    (he : ∀ i, a ≤ |t-(r i).re|) :
    a * |p.derivative.eval t| ≤ (m:ℝ) * |p.eval t| := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,h.derivative_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha).trans ?_
  rw [mul_sum,h.eval_eq]
  have ht (i : Fin m) : a ≤ ‖(t:ℂ)-r i‖ := (he i).trans (re_gap t (r i))
  calc
    _ ≤ ∑ _i : Fin m, ∏ j, ‖(t:ℂ)-r j‖ := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_prod]
      exact (mul_le_mul_of_nonneg_right (ht i)
        (prod_nonneg fun _ _ => norm_nonneg _)).trans_eq (mul_prod_erase _ (fun j => ‖(t:ℂ)-r j‖) hi)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end UniqueCFT.Rigidity.RealPreparation
end
