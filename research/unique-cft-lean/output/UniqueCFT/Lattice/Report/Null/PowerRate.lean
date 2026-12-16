module

public import UniqueCFT.Lattice.Report.Null.Power
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pair of marks at exponents a,e read at exponent f loses
strictly more than the m-th power on geometric annuli whenever
m < a+e-f. Finite nilpotent corrections only introduce polynomial
factors in the number of scale steps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter
open Real (exp log exp_pos)
open scoped Topology

variable {V W Z X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {b p m : ℕ} {a e f : ℝ}

def PowerEstimate (b p : ℕ) (d : ℝ) (A : V ≃L[ℝ] V) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ,
    ‖A.toContinuousLinearMap^k‖ ≤ D*(1+(k:ℝ))^p * exp (-log b*d)^k ∧
    ‖A.symm.toContinuousLinearMap^k‖ ≤ D*(1+(k:ℝ))^p * ((exp (-log b*d))⁻¹)^k

private theorem rate_less (hb : 1 < b) (hm : (m:ℝ) < a+e-f) :
    (b:ℝ)^m * (exp (-log b*f))⁻¹ * exp (-log b*a) * exp (-log b*e) < 1 := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  have h : (b:ℝ)^m = exp ((m:ℝ)*log b) := by
    rw [Real.exp_natCast_mul,Real.exp_log (zero_lt_one.trans hb')]
  rw [h,← Real.exp_neg,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
  have h' := mul_neg_of_pos_of_neg (Real.log_pos hb') (sub_neg.mpr hm)
  convert h' using 1
  ring

theorem power_decay (A : V ≃L[ℝ] V) (E : W ≃L[ℝ] W) (F : Z ≃L[ℝ] Z) (C : X ≃L[ℝ] X)
    (hc : ∀ n : ℕ, ‖C.toContinuousLinearMap^n‖ ≤ ‖F.symm.toContinuousLinearMap^n‖ *
      ‖A.toContinuousLinearMap^n‖ * ‖E.toContinuousLinearMap^n‖)
    (ha : PowerEstimate b p a A) (he : PowerEstimate b p e E) (hf : PowerEstimate b p f F)
    (hb : 1 < b) (hm : (m:ℝ) < a+e-f) :
    Tendsto (fun n : ℕ => ((b:ℝ)^n)^m * ‖C.toContinuousLinearMap^n‖) atTop (𝓝 0) := by
  obtain ⟨U,hU,hu⟩ := ha
  obtain ⟨D,hD,hd⟩ := he
  obtain ⟨L,hL,hl⟩ := hf
  let z := (b:ℝ)^m * (exp (-log b*f))⁻¹ * exp (-log b*a) * exp (-log b*e)
  have hz : 0 ≤ z := by unfold z; positivity
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (p+p+p) hz
    (rate_less hb hm)).const_mul (L*U*D*(2:ℝ)^(p+p+p))
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := (hc n).trans (mul_le_mul
    (mul_le_mul (hl n).2 (hu n).1 (norm_nonneg _) (by positivity))
    (hd n).1 (norm_nonneg _) (by positivity))
  have hw := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(n:ℝ))
    (show 1+(n:ℝ) ≤ 2*n by linarith) (p+p+p)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((b:ℝ)^n)^m)).trans ?_
  calc
    _ = L*U*D*(1+(n:ℝ))^(p+p+p) * z^n := by
      unfold z
      rw [pow_right_comm]
      simp only [mul_pow,pow_add]
      ring
    _ ≤ L*U*D*(2*(n:ℝ))^(p+p+p) * z^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (pow_nonneg hz _)
    _ = _ := by rw [mul_pow]; ring

end UniqueCFT.Report.Null
end
