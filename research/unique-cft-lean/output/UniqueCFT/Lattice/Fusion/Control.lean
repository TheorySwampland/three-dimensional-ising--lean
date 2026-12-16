module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A one-sided Laplace comparison turns concentration in a reference
sector into a first-moment lower bound in a different sector. Both
positive functionals may have arbitrary total mass, including zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

theorem laplace_controls {Ω : Type*} (L N : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (hL : Monotone L) (hN : Monotone N) (A : Ω → ℝ) (hA : 0 ≤ A) {t : ℝ} (ht : 0 < t)
    (h : L (fun ω => Real.exp (-(t * A ω))) ≤ N (fun ω => Real.exp (-(t * A ω)))) :
    t * (L 1 - L A) ≤ Real.exp 1 * N 1 + Real.exp t * t ^ 2 * N ((A - 1) ^ 2) := by
  let F (ω : Ω) := Real.exp (-(t * A ω))
  have he (ω) : Real.exp t * F ω = Real.exp (t * (1 - A ω)) := by
    unfold F
    rw [← Real.exp_add]
    congr 1
    ring
  have hl : t • (1 - A) ≤ Real.exp t • F := by
    intro ω
    change t * (1 - A ω) ≤ Real.exp t * F ω
    rw [he]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hu : Real.exp t • F ≤ Real.exp 1 • (1 : Ω → ℝ) +
      (Real.exp t * t ^ 2) • ((A - 1) ^ 2) := by
    intro ω
    change Real.exp t * F ω ≤ Real.exp 1 * 1 + Real.exp t * t ^ 2 * (A ω - 1) ^ 2
    rw [he, mul_one]
    rcases le_total (t * (1 - A ω)) 1 with hm | hm
    · exact (Real.exp_le_exp.mpr hm).trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _)))
    · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
      have hs : 1 ≤ t ^ 2 * (A ω - 1) ^ 2 := by
        rw [← mul_pow, ← neg_sub 1, mul_neg, neg_sq]
        exact one_le_pow₀ hm
      have ht' : t * (1 - A ω) ≤ t :=
        mul_le_of_le_one_right ht.le (sub_le_self _ (hA ω))
      rw [mul_assoc]
      exact (Real.exp_le_exp.mpr ht').trans (le_mul_of_one_le_right (Real.exp_pos _).le hs)
  have hmid : L (Real.exp t • F) ≤ N (Real.exp t • F) := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos t).le
  simpa only [map_add, map_sub, map_smul, smul_eq_mul] using
    (hL hl).trans (hmid.trans (hN hu))

/-- First choose the Laplace parameter, then a finite number of shells
and a single permitted error for all separated pairs. -/
theorem choose_precision {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ t : ℝ), 0 < m ∧ 0 < δ ∧ 0 < t ∧ δ + C / m ≤ ε ∧
      Real.exp 1 * C + Real.exp t * t ^ 2 * (2*δ + 2*(C+C)/m) ≤ t * ε := by
  let t := 2 * (Real.exp 1 * C) / ε
  have ht : 0 < t := by unfold t; positivity
  let A := Real.exp t * t ^ 2
  have hA : 0 < A := by unfold A; positivity
  let δ := min (ε / 2) (Real.exp 1 * C / (6 * A))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (C / δ)
  have hm' : 0 < (m : ℝ) := (div_pos hC hd).trans hm
  have hdiv : C / m ≤ δ :=
    (div_le_iff₀ hm').mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hm).le)
  refine ⟨m, δ, t, Nat.cast_pos.mp hm', hd, ht, ?_, ?_⟩
  · linarith only [show δ ≤ ε / 2 from min_le_left .., hdiv]
  · have hsmall : δ * (6 * A) ≤ Real.exp 1 * C :=
      (le_div_iff₀ (by positivity : 0 < 6 * A)).mp (min_le_right ..)
    have h₁ : t * ε = 2 * (Real.exp 1 * C) := div_mul_cancel₀ _ hε.ne'
    have h₂ : 2 * (C + C) / m ≤ 4 * δ := by
      rw [show 2 * (C+C) / m = 4 * (C / m) by ring]
      exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
    rw [h₁]
    change Real.exp 1 * C + A * _ ≤ _
    linarith only [hsmall, mul_le_mul_of_nonneg_left h₂ hA.le]

end UniqueCFT.Fusion

end
