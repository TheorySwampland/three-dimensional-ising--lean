module

public import UniqueCFT.Lattice.Report.Response.Block.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two actual instruments supported at the same width. Their
cross-multiplied difference has exactly zero magnetic response
and its second moment is controlled by the original discrepancy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}
    {D : ℝ}

def mark (W : Allowed P s) : SpinConfiguration → ℝ := reading W.copies P.menu.mark

def strength (W : Allowed P s) : ℝ := coefficient ν P.L s (mark W)

def Close (W V : Allowed P s) (D : ℝ) : Prop :=
  (∫ σ, (mark W σ - mark V σ)^2 ∂ν.val.toMeasure) ≤ D^2

def cancel (W V : Allowed P s) : SpinConfiguration → ℝ :=
  strength V • mark W - strength W • mark V

theorem mark_local (W : Allowed P s) : SpinLocal (box s) (mark W) :=
  reading_local W.reportAt.sites _

theorem mark_bound (W : Allowed P s) (σ : SpinConfiguration) : |mark W σ| ≤ 1 :=
  Law.abs_mean_bound _ W.reportAt.score

theorem strength_lower (W : Allowed P s) : P.menu.low ≤ strength W := W.reportAt.lower

theorem strength_pos (W : Allowed P s) : 0 < strength W :=
  P.menu.nonzero.trans_le (strength_lower W)

theorem strength_upper (W : Allowed P s) : strength W ≤ P.K := by
  rw [strength,mark,W.reading_eq]
  have h := W.coefficient
  rw [Response.gain,one_div,inv_inv,Nat.floor_natCast] at h
  exact h.2

theorem close_two (W V : Allowed P s) : Close W V 2 := by
  have hi : SpinLocal (box s) (fun σ => mark W σ - mark V σ) :=
    fun σ τ he => congrArg₂ (· - ·) (mark_local W σ τ he) (mark_local V σ τ he)
  unfold Close
  apply le_trans _ (show (∫ _ : SpinConfiguration, (2:ℝ)^2 ∂ν.val.toMeasure) ≤ (2:ℝ)^2 by simp)
  apply integral_mono (hi.square.integrable _) (integrable_const _)
  intro σ
  change (mark W σ - mark V σ)^2 ≤ (2:ℝ)^2
  rw [← sq_abs (mark W σ - mark V σ)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    ((add_le_add (mark_bound W σ) (mark_bound V σ)).trans_eq (show (1:ℝ)+1 = 2 by norm_num))) _

variable {W V : Allowed P s}

theorem diff_local (W V : Allowed P s) : SpinLocal (box s) (mark W - mark V) :=
  fun σ τ he => congrArg₂ (· - ·) (mark_local W σ τ he) (mark_local V σ τ he)

theorem Close.strength_dist (h : Close W V D) (hd : 0 < D) :
    |strength W - strength V| ≤ P.K * D := by
  simp only [strength,coefficient]
  rw [← mul_sub,← map_sub,
    abs_mul,abs_of_pos (arm_pos ν s),mul_comm]
  exact coefficient_bound P.magnetic W.pos (diff_local W V) hd h

theorem Close.reference_dist (h : Close W V D) (hd : 0 < D) {B : ℝ}
    (hp : 0 < V.referenceGain n) (hu : V.referenceGain n ≤ B) :
    |W.referenceGain n - V.referenceGain n| ≤ B * (P.K / P.menu.low) * D := by
  have hw := strength_pos W
  have hv := strength_pos V
  have hm := P.menu.nonzero
  have hk := P.magnetic.positive
  have he : W.referenceGain n - V.referenceGain n =
      V.referenceGain n * (strength V - strength W) / strength W := by
    change arm ν s / (strength W * unit ν p (s*n)) - arm ν s / (strength V * unit ν p (s*n)) =
      arm ν s / (strength V * unit ν p (s*n)) * (strength V - strength W) / strength W
    simp only [div_eq_mul_inv,mul_inv]
    field_simp
  rw [he,abs_div,abs_of_pos hw,abs_mul,abs_of_pos hp,abs_sub_comm]
  have : 0 < B := hp.trans_le hu
  apply (div_le_div₀ (by positivity : 0 ≤ B * (P.K * D)) (mul_le_mul hu (h.strength_dist hd) (abs_nonneg _)
    (hp.le.trans hu)) hm (strength_lower W)).trans_eq
  ring

theorem cancel_local (W V : Allowed P s) : SpinLocal (box s) (cancel W V) := by
  intro σ τ h
  simp only [cancel,Pi.sub_apply,Pi.smul_apply,mark_local W σ τ h,mark_local V σ τ h]

theorem cancel_zero (W V : Allowed P s) : P.L (cancel W V) = 0 := by
  simp only [cancel,map_sub,map_smul,smul_eq_mul,strength,coefficient]
  ring

theorem cancel_centered (W V : Allowed P s) : (∫ σ, cancel W V σ ∂ν.val.toMeasure) = 0 := by
  simp only [cancel,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [integral_sub (((mark_local W).integrable _).const_mul _)
    (((mark_local V).integrable _).const_mul _),integral_const_mul,integral_const_mul]
  rw [show (∫ σ, mark W σ ∂ν.val.toMeasure) = 0 from W.reportAt.centered,
    show (∫ σ, mark V σ ∂ν.val.toMeasure) = 0 from V.reportAt.centered,mul_zero,mul_zero,sub_self]

theorem Close.cancel_bound (h : Close W V D) (hd : 0 < D) :
    (∫ σ, cancel W V σ ^ 2 ∂ν.val.toMeasure) ≤ (2*P.K*D)^2 := by
  have he (σ : SpinConfiguration) : cancel W V σ =
      strength V * (mark W σ - mark V σ) + (strength V - strength W) * mark V σ := by
    simp only [cancel,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h₁ : (∫ σ, (strength V * (mark W σ - mark V σ))^2 ∂ν.val.toMeasure) ≤ (P.K*D)^2 := by
    simp only [mul_pow,integral_const_mul]
    exact mul_le_mul (pow_le_pow_left₀ (strength_pos V).le (strength_upper V) _) h
      (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have h₂ : (∫ σ, ((strength V - strength W) * mark V σ)^2 ∂ν.val.toMeasure) ≤ (P.K*D)^2 := by
    have ht : (∫ σ, mark V σ ^ 2 ∂ν.val.toMeasure) ≤ 1^2 :=
      reading_second ν V.copies V.reportAt.score
    simp only [mul_pow,integral_const_mul]
    rw [← sq_abs (strength V - strength W),abs_sub_comm]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h.strength_dist hd) _) ht
      (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  simp_rw [he]
  exact (square_add_bound (((diff_local W V).memLp_two ν.val).const_mul _)
    (((mark_local V).memLp_two ν.val).const_mul _) h₁ h₂).trans_eq (by ring)

end UniqueCFT.Report.Restart
end
