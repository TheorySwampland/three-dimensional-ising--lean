module

public import UniqueCFT.Analysis.Rigidity.Profile.Grid
public import UniqueCFT.Analysis.Rigidity.Profile.Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A lattice bound polynomial in the interior diameter and decaying
in the last position gives the exterior estimate on every normalized
mesh. Only polynomial growth of the normalization is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b q : ℕ} {K s : ℝ} {f : Grid (Option ι × Fin 3) → V}

theorem remote_power (C : V ≃L[ℝ] V) (hb : 2 ≤ b)
    (hs : 0 < s) (hK : 0 ≤ K)
    (hu : ∀ y u, 1 ≤ ‖realPoint u‖ →
      ‖realPoint u‖^s * ‖f (extendGrid y u)‖ ≤ K * extent y ^ q)
    (R : ℝ) (hR : 0 < R) :
    ∃ Q : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ k y u,
      ‖site b k y‖ ≤ R → 1 + 2*R ≤ ‖site b k u‖ →
      ‖normalized C f k (extendGrid y u)‖ ≤ B * ((b:ℝ)^k)^Q / ‖site b k u‖^s := by
  let A := C.symm.toContinuousLinearMap
  obtain ⟨m,hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt (base_one hb)).eventually_ge_atTop ‖A‖ |>.exists
  have hp (k : ℕ) (x : V) : ‖(A^k) x‖ ≤ ((b:ℝ)^k)^m * ‖x‖ := by
    rw [← pow_mul,mul_comm k m,pow_mul]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ' ((b:ℝ)^m),mul_apply_eq_comp,mul_assoc]
      exact (A.le_opNorm _).trans (mul_le_mul hm ih (norm_nonneg _) (by positivity))
  refine ⟨m+q,K*(1+R)^q,by positivity,fun k y u hy hz => ?_⟩
  have ht := one_le_pow₀ (base_one hb).le (n := k)
  have hz' : 1 ≤ ‖site b k u‖ := by linarith
  have hw : ‖site b k u‖ ≤ ‖realPoint u‖ := by
    rw [realPoint_site hb k u,norm_smul_of_nonneg (zero_le_one.trans ht)]
    exact le_mul_of_one_le_left (norm_nonneg _) ht
  have he : extent y ≤ (b:ℝ)^k * (1+R) := by
    rw [extent,realPoint_site hb k y,norm_smul_of_nonneg (zero_le_one.trans ht),mul_add,mul_one]
    exact add_le_add ht (mul_le_mul_of_nonneg_left hy (zero_le_one.trans ht))
  rw [le_div_iff₀' (Real.rpow_pos_of_pos (zero_lt_one.trans_le hz') _)]
  calc
    _ ≤ ‖realPoint u‖^s * (((b:ℝ)^k)^m * ‖f (extendGrid y u)‖) :=
      mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hw hs.le) (hp _ _) (norm_nonneg _)
        (by positivity)
    _ = ((b:ℝ)^k)^m * (‖realPoint u‖^s * ‖f (extendGrid y u)‖) := mul_left_comm _ _ _
    _ ≤ ((b:ℝ)^k)^m * (K * ((b:ℝ)^k * (1+R))^q) :=
      mul_le_mul_of_nonneg_left ((hu y u (hz'.trans hw)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (extent_pos _).le he _) hK)) (by positivity)
    _ = _ := by rw [mul_pow,pow_add]; ring

end UniqueCFT.Rigidity.Profile
end
