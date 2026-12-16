module

public import UniqueCFT.Analysis.CompactBound.Threshold
public import UniqueCFT.Analysis.CompactBound.Multiplier
public import UniqueCFT.Analysis.CompactBound.Projection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! An exponentially decaying norm bound after removing the finitely many
eigenspaces below a fixed logarithmic threshold. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.CompactBound

open Real (exp exp_pos)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T A : H →L[ℝ] H} {L g t : ℝ}

theorem remainder (hc : IsCompactOperator T) (ht : T.IsSymmetric)
    (hp : ∀ b : ℝ, ∀ x, x ≠ 0 → T x = b • x → 0 < b ∧ b ≤ 1)
    (hpos : 0 ≤ t)
    (ha : ∀ d : ℝ, ∀ x, T x = exp (-d) • x → A x = exp (-t*d) • x)
    {s : Finset ℝ} (hs : ∀ d, d ∈ s ↔ d ∈ exponents T L)
    (hg : ∀ d : ℝ, 0 ≤ d → L < d →
      (∃ x : H, x ≠ 0 ∧ T x = exp (-d) • x) → L+g ≤ d)
    (x : H) : ‖A x - ∑ d ∈ s, exp (-t*d) • proj T d x‖ ≤ exp (-t*(L+g))*‖x‖ := by
  let B : H →L[ℝ] H := A - ∑ d ∈ s, exp (-t*d) • proj T d
  have hB (y : H) : B y = A y - ∑ d ∈ s, exp (-t*d) • proj T d y := by
    simp only [B,sub_apply,sum_apply,smul_apply]
  rw [← hB]
  refine norm_of_eigen hc ht (exp_pos _).le ?_ x
  intro b y hy
  by_cases hzero : y = 0
  · simp [hzero]
  obtain ⟨hb,hb'⟩ := hp b y hzero hy
  let d := -Real.log b
  have hd : 0 ≤ d := neg_nonneg.mpr (Real.log_nonpos hb.le hb')
  have hby : T y = exp (-d) • y := by
    rw [show -d = Real.log b by exact neg_neg _,Real.exp_log hb,hy]
  have hex : ∃ z : H, z ≠ 0 ∧ T z = exp (-d) • z := ⟨y,hzero,hby⟩
  rw [hB,ha d y hby]
  by_cases hl : d ≤ L
  · rw [proj_sum ht hby ((hs d).mpr ⟨hd,hl,hex⟩) (fun e => exp (-t*e)),sub_self,
      map_zero,smul_zero,norm_zero]
    exact ⟨rfl,mul_nonneg (exp_pos _).le (norm_nonneg _)⟩
  · have hn : d ∉ s := fun h => hl ((hs d).mp h).2.1
    rw [proj_sum_zero ht hby hn (fun e => exp (-t*e)),sub_zero]
    refine ⟨?_,?_⟩
    · rw [map_smul,hy,smul_comm]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hg d hd (lt_of_not_ge hl) hex) (neg_nonpos.mpr hpos)))
        (norm_nonneg _)

end UniqueCFT.CompactBound
end
