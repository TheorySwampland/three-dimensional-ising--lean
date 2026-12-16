module

public import UniqueCFT.Analysis.Rigidity.Ward.Flow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp

/-! A finite logarithm for a unipotent step. The primitive of the
geometric sum has exponential inverse to 1 − t N. The construction
works in a noncommutative real Banach algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Finset NormedSpace

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

def primitive (N : R) (m : ℕ) (t : ℝ) : R :=
  ∑ i ∈ range m, (t^(i+1)/((i:ℝ)+1)) • (N^(i+1))

def logStep (m : ℕ) (U : R) : R := -primitive (1-U) m 1

theorem primitive_commute (N : R) (m : ℕ) (s t : ℝ) :
    Commute (primitive N m s) (primitive N m t) := by
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact ((((Commute.refl N).pow_left (i+1)).pow_right (j+1)).smul_left _).smul_right _

theorem primitive_deriv (N : R) (m : ℕ) (t : ℝ) :
    HasDerivAt (primitive N m) (N * ∑ i ∈ range m, (t • N)^i) t := by
  have h (i : ℕ) : HasDerivAt (fun s : ℝ => s^(i+1)/((i:ℝ)+1)) (t^i) t := by
    have hh := (hasDerivAt_pow (i+1) t).div_const ((i:ℝ)+1)
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_div_cancel_left₀ _ (by positivity)] at hh
    exact hh
  rw [mul_sum]
  simp_rw [smul_pow,mul_smul_comm,← pow_succ']
  exact HasDerivAt.fun_sum (u := range m) (fun i _ => (h i).smul_const _)

theorem primitive_nilpotent {N : R} {m : ℕ} (hn : N^m = 0) (t : ℝ) :
    primitive N m t ^ m = 0 := by
  let X := ∑ i ∈ range m, (t^(i+1)/((i:ℝ)+1)) • (N^i)
  have hc : Commute N X := Commute.sum_right _ _ _ fun i _ =>
    ((Commute.refl N).pow_right i).smul_right _
  have he : primitive N m t = N * X := by
    simp only [primitive,X,mul_sum,mul_smul_comm,← pow_succ']
  rw [he,hc.mul_pow,hn,zero_mul]

variable [CompleteSpace R]

theorem exp_commuting_curve {f : ℝ → R} {t : ℝ} {v : R} (hd : HasDerivAt f v t)
    (hc : ∀ s, Commute (f t) (f s)) :
    HasDerivAt (fun s => exp (f s)) (exp (f t) * v) t := by
  have he : HasFDerivAt exp (1 : R →L[ℝ] R) (f t - f t) := by
    rw [sub_self]
    exact hasFDerivAt_exp_zero
  have ht := (he.comp_hasDerivAt t (hd.sub_const (f t))).const_mul (exp (f t))
  rw [one_apply_eq_self] at ht
  refine ht.congr_of_eventuallyEq (.of_forall fun s => ?_)
  have h := (hc s).sub_right (Commute.refl (f t))
  have e (x : R) : x ∈ Metric.eball (0:R) (expSeries ℝ R).radius :=
    (expSeries_radius_eq_top ℝ R).symm ▸ edist_lt_top _ _
  change exp (f s) = exp (f t) * exp (f s - f t)
  rw [← exp_add_of_commute_of_mem_ball h (e _) (e _),add_sub_cancel]

theorem primitive_inverse {N : R} {m : ℕ} (hn : N^m = 0) (t : ℝ) :
    exp (primitive N m t) * (1 - t • N) = 1 := by
  let f (s : ℝ) := exp (primitive N m s) * (1 - s • N)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have h := exp_commuting_curve (primitive_deriv N m s) (primitive_commute N m s)
    have h' := h.fun_mul (((hasDerivAt_id' s).smul_const N).const_sub 1)
    rw [one_smul,mul_assoc,mul_assoc,geom_sum_mul_neg,smul_pow,hn,
      smul_zero,sub_zero,mul_one,mul_neg,add_neg_cancel] at h'
    exact h'
  have hz := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have he : primitive N m 0 = 0 := by simp [primitive]
  simpa only [f,he,exp_zero,zero_smul,sub_zero,one_mul] using hz

theorem exp_logStep {U : R} {m : ℕ} (h : (U-1)^m = 0) : exp (logStep m U) = U := by
  have hn : (1-U)^m = 0 := by rw [← neg_sub,neg_pow,h,mul_zero]
  have he := primitive_inverse hn 1
  rw [one_smul,sub_sub_cancel] at he
  let Y := primitive (1-U) m 1
  have e (x : R) : x ∈ Metric.eball (0:R) (expSeries ℝ R).radius :=
    (expSeries_radius_eq_top ℝ R).symm ▸ edist_lt_top _ _
  have hz : exp (-Y) * exp Y = 1 := by
    rw [← exp_add_of_commute_of_mem_ball (Commute.refl Y).neg_left (e _) (e _),
      neg_add_cancel,exp_zero]
  exact (mul_one (exp (-Y))).symm.trans ((congrArg (exp (-Y) * ·) he.symm).trans
    (by rw [← mul_assoc,show primitive (1-U) m 1 = Y from rfl,hz,one_mul]))

end UniqueCFT.Rigidity.Ward
end
