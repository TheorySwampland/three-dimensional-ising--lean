module

public import UniqueCFT.Analysis.Stencil.Weight
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exactness on vector polynomials and the uniform first-derivative
estimate. In order n+1 the remainder uses only the norm of the
derivative of order n+2 on the short sampling interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Stencil

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}

theorem polynomial (n : ℕ) (ht : 0 < t) (a : ℕ → E) :
    slope n t (fun s => ∑ k ∈ Finset.range (n+2), s^k • a k) = a 1 := by
  have he i : weight n i • (∑ k ∈ Finset.range (n+2), (node n i * t)^k • a k) =
      ∑ k ∈ Finset.range (n+2), (weight n i * node n i ^ k) • (t^k • a k) := by
    simp only [Finset.smul_sum, mul_pow, mul_smul]
  unfold slope
  simp_rw [he]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · rw [moment n (by omega : 1 ≤ n + 1), ite_eq_left rfl, one_smul, pow_one,
      inv_smul_smul₀ ht.ne']
  intro k hk hne
  rw [moment n (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), ite_eq_right hne, zero_smul]

theorem taylor (n : ℕ) (ht : 0 < t) (f : ℝ → E) (s : Set ℝ) :
    slope n t (taylorWithinEval f (n+1) s 0) = derivWithin f s 0 := by
  let a k := ((k.factorial : ℝ)⁻¹) • iteratedDerivWithin k f s 0
  have he : taylorWithinEval f (n+1) s 0 =
      fun x => ∑ k ∈ Finset.range (n+2), x^k • a k := by
    funext x
    rw [taylor_within_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [sub_zero, mul_comm, mul_smul]
  rw [he, polynomial n ht]
  simp [a, iteratedDerivWithin_one]

def errorCost (n : ℕ) : ℝ := cost n * ((n : ℝ) + 1) ^ (n + 2)

theorem errorCost_nonneg (n : ℕ) : 0 ≤ errorCost n :=
  mul_nonneg (cost_nonneg n) (by positivity)

theorem norm_slope_sub_deriv (n : ℕ) (ht : 0 < t)
    {f : ℝ → E} {M : ℝ} (hf : ContDiff ℝ ∞ f)
    (hM : ∀ s, ‖iteratedDeriv (n+2) f s‖ ≤ M) :
    ‖slope n t f - deriv f 0‖ ≤ errorCost n * M * t ^ (n+1) := by
  let r := ((n : ℝ)+1) * t
  have hr : 0 < r := by unfold r; positivity
  let S := Icc 0 r
  have hmd := (norm_nonneg _).trans (hM 0)
  have hc : ContDiff ℝ ((n+1 : ℕ) + 1) f := hf.of_le (by simp)
  have hw (s : ℝ) (hs : s ∈ S) :
      ‖iteratedDerivWithin (n+1+1) f S s‖ ≤ M := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr) _ hs]
    · exact hM s
    exact (hf.of_le (by simp)).contDiffAt
  have he (i : Fin (n+2)) :
      ‖f (node n i * t) - taylorWithinEval f (n+1) S 0 (node n i * t)‖ ≤ M * r^(n+2) := by
    have hx : node n i * t ∈ S := ⟨mul_nonneg (node_bounds n i).1 ht.le,
      mul_le_mul_of_nonneg_right (node_bounds n i).2 ht.le⟩
    refine (taylor_mean_remainder_bound (n := n+1) hc.contDiffOn hx hw).trans ?_
    rw [sub_zero]
    exact (div_le_self (mul_nonneg hmd (pow_nonneg hx.1 _)) (by exact_mod_cast Nat.factorial_pos (n+1))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) hmd)
  have hu := norm_slope (n := n) (f := fun s => f s - taylorWithinEval f (n+1) S 0 s) ht he
  rw [slope_sub n t f (taylorWithinEval f (n+1) S 0), taylor n ht,
    ((hf.differentiable (by simp)) 0).derivWithin
      (uniqueDiffOn_Icc hr 0 (left_mem_Icc.mpr hr.le))] at hu
  refine hu.trans_eq ?_
  unfold r errorCost
  rw [mul_pow, pow_succ t (n+1)]
  field_simp

end UniqueCFT.Stencil
end
