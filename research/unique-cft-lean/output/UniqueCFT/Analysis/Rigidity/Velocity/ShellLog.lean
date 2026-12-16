module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellPath
import Mathlib.Tactic.Linarith

/-! Normalize all logarithmic increments in a shell by the *same*
negative number. The pair estimate has no lower cutoff on distances. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Set Real Metric
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {ε C t a : ℝ} {x u : E} {p U : ι → E}

def LogFit (F : E → ℝ) (ε a : ℝ) (p V : ι → E) : Prop :=
  (∀ i, Near F ε (p i) (V i)) ∧
    ∀ i j, ‖V j - V i - (log ‖p j-p i‖/a) • (p j-p i)‖ ≤ ε*‖p j-p i‖

theorem LogFit.restrict (h : LogFit F ε a p U) {κ : Type*} (e : κ → ι) :
    LogFit F ε a (p ∘ e) (U ∘ e) :=
  ⟨fun i => h.1 (e i),fun i j => h.2 (e i) (e j)⟩

theorem LogFit.strong (h : LogFit F ε a p U) (ha : a < 0) (i j : ι)
    (hd : ‖p j-p i‖ ≤ exp a) :
    (1-ε)*‖p j-p i‖^2 ≤ ⟪p j-p i,U j-U i⟫ := by
  by_cases hx : p j-p i = 0
  · simp [hx]
  have hl : 1 ≤ log ‖p j-p i‖/a := (le_div_iff_of_neg ha).mpr
    (by simpa only [one_mul] using (Real.log_le_iff_le_exp (norm_pos_iff.mpr hx)).mpr hd)
  have ht := (abs_real_inner_le_norm (p j-p i) _).trans
    (mul_le_mul_of_nonneg_left (h.2 i j) (norm_nonneg _))
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at ht
  linarith only [(abs_le.mp ht).1,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖p j-p i‖)]

omit [InnerProductSpace ℝ E] in
theorem close_log {z : E} (hz : z ≠ 0) (hx : ‖x-z‖ ≤ ‖z‖/2) :
    |log ‖x‖-log ‖z‖| ≤ 3 := by
  have hp := norm_pos_iff.mpr hz
  have h₁ : ‖z‖ ≤ 2*‖x‖ := by
    linarith only [hx,norm_sub_norm_le z x,norm_sub_rev z x]
  have h₂ : ‖x‖ ≤ 2*‖z‖ := by linarith only [hx,hp,norm_sub_norm_le x z]
  have hp' : 0 < ‖x‖ := by linarith
  have h₃ := Real.log_le_log hp h₁
  have h₄ := Real.log_le_log hp' h₂
  rw [Real.log_mul (by norm_num) hp'.ne'] at h₃
  rw [Real.log_mul (by norm_num) hp.ne'] at h₄
  have h₅ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [abs_le]
  constructor <;> linarith only [h₃,h₄,h₅]

end UniqueCFT.Rigidity.Velocity.Shell
end
