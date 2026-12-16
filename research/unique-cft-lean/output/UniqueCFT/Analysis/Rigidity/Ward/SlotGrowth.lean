module

public import UniqueCFT.Analysis.Rigidity.Profile.Decay
public import UniqueCFT.Analysis.Rigidity.Ward.InnerOrder
public import UniqueCFT.Analysis.Rigidity.Ward.Offset
import Mathlib.Tactic.Ring

/-! A normalized interior leg has a polynomial envelope in the
mesh, uniform over every smaller radius. Away from energy three
its exact discrete recurrence removes the entire leg. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile Filter Real
open scoped Topology

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {b : ℕ} (C : F →L[ℝ] F) (T : E →L[ℝ] E)
    (P : ℕ → E →L[ℝ] F) (v : E)

def legValue (n r : ℕ) := (C^n) (P r ((T^n) v))

theorem leg_growth (hb : 2 ≤ b)
    (hP : ∃ s : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ r, ‖P r‖ ≤ K * ((b:ℝ)^r)^s) :
    ∃ Q : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ n r : ℕ, r ≤ n →
      ‖legValue C T P v n r‖ ≤ L * ((b:ℝ)^n)^Q := by
  obtain ⟨s,K,hK,h⟩ := hP
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (‖C‖*‖T‖) (base_one hb)
  refine ⟨a+s,K*‖v‖,by positivity,fun n r hr => ?_⟩
  have he : ‖P r‖ ≤ K * ((b:ℝ)^n)^s :=
    (h r).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (base_one hb).le hr) _) hK)
  refine (norm_power C n _).trans ?_
  refine (mul_le_mul_of_nonneg_left (((P r).le_opNorm _).trans
    (mul_le_mul he (norm_power T n v) (norm_nonneg _) (by positivity))) (by positivity)).trans ?_
  have hg : ‖C‖^n * ‖T‖^n ≤ ((b:ℝ)^n)^a := by
    rw [← mul_pow,pow_right_comm (b:ℝ)]
    exact pow_le_pow_left₀ (by positivity) ha.le n
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left hg
    (show 0 ≤ K * ‖v‖ * ((b:ℝ)^n)^s by positivity)) (le_of_eq ?_))
  · ring
  · rw [pow_add]; ring

theorem leg_offset (d i j : ℕ) (hb : 2 ≤ b)
    (hP : ∃ s : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ r, ‖P r‖ ≤ K * ((b:ℝ)^r)^s) :
    ∃ Q : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k in atTop,
      ‖legValue C T P v (k+i+j) (k/(d+1)+i)‖ ≤ L * ((b:ℝ)^(k+i+j))^Q := by
  obtain ⟨Q,L,hL,h⟩ := leg_growth C T P v hb hP
  exact ⟨Q,L,hL,.of_forall fun k => h _ _ (by have := Nat.div_le_self k (d+1); omega)⟩

theorem leg_discard {e : ℝ} {m n : ℕ} (hb : 2 ≤ b) (he : e ≠ 3)
    (hC : (C-exp (-e*log b) • 1)^m = 0) (hT : (T-exp (3*log b) • 1)^n = 0)
    (L : F →L[ℝ] W) (d : ℕ) :
    Discard (fun k i j => L (legValue C T P v (k+i+j) (k/(d+1)+i))) := by
  have h : exp ((3-e)*log b) ≠ 1 := by
    rw [Ne,Real.exp_eq_one_iff]
    exact mul_ne_zero (sub_ne_zero.mpr he.symm) (Real.log_pos (base_one hb)).ne'
  exact Discard.order (m := m+n) h fun k i =>
    ((Order.inner hC hT (P (k/(d+1)+i)) v).map L).offset (k+i)

end UniqueCFT.Rigidity.Ward
end
