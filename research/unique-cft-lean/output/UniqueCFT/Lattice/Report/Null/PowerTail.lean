module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An explicit bound for the tail of a series whose weighted
differences have two spare powers of decay. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter
open scoped Topology

def spare (n : ℕ) : ℝ := 1 / (1+(n:ℝ))^2

theorem spare_sum : Summable spare := by
  have hs := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  exact hs.congr fun j => by rw [Nat.cast_add,Nat.cast_one,add_comm]; rfl

theorem spare_pos (n : ℕ) : 0 ≤ spare n := by unfold spare; positivity

variable {D C t : ℝ} {u : ℕ → ℝ} {p : ℕ}

theorem power_limit (h : ∀ n : ℕ, (1+(n:ℝ))^2 * |u (n+1)-u n| ≤ C) :
    ∃ t, Tendsto u atTop (𝓝 t) := by
  have hs : Summable (fun n => u (n+1) - u n) := by
    refine Summable.of_norm_bounded (spare_sum.mul_left C) fun n => ?_
    rw [Real.norm_eq_abs,spare,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact h n
  have ht := hs.hasSum.tendsto_sum_nat
  simp only [Finset.sum_range_sub] at ht
  exact ⟨_,(ht.add_const (u 0)).congr fun n => sub_add_cancel _ _⟩

theorem power_tail (hD : 0 ≤ D) (h : ∀ n : ℕ,
    (1+(n:ℝ))^(p+2) * (D * |u (n+1)-u n|) ≤ C)
    (hu : Tendsto u atTop (𝓝 t)) (n : ℕ) :
    (1+(n:ℝ))^p * (D * |u n-t|) ≤ C * (∑' j, spare j) := by
  rw [abs_sub_comm,← mul_assoc]
  have hC : 0 ≤ C := le_trans (by positivity) (h 0)
  let W := (1+(n:ℝ))^p * D
  have hW : 0 ≤ W := by unfold W; positivity
  have hh (j : ℕ) : W * |u (n+(j+1)) - u (n+j)| ≤ C * spare j := by
    rw [spare,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    have h₁ : (1+(n:ℝ))^p ≤ (1+((n+j:ℕ):ℝ))^p :=
      pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr
        (Nat.le_add_right _ _)) _) _
    have h₂ : (1+(j:ℝ))^2 ≤ (1+((n+j:ℕ):ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr
        (Nat.le_add_left _ _)) _) _
    refine le_trans ?_ (h (n+j))
    rw [pow_add,←Nat.add_assoc n j 1]
    unfold W
    exact (show _ = ((1+(n:ℝ))^p * (1+(j:ℝ))^2) *
      (D * |u (n+j+1) - u (n+j)|) by ac_rfl).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
          (by positivity))
  have htn : Tendsto (fun m => u (n+m)) atTop (𝓝 t) :=
    (hu.comp (tendsto_add_atTop_nat n)).congr fun m => congrArg u (Nat.add_comm m n)
  refine le_of_tendsto ((htn.sub_const (u n)).abs.const_mul W) ?_
  refine .of_forall fun m => ?_
  change W * |u (n+m)-u n| ≤ _
  have he : u (n+m) - u n = ∑ j ∈ Finset.range m, (u (n+(j+1)) - u (n+j)) := by
    simpa only [Nat.add_zero] using (Finset.sum_range_sub (fun j => u (n+j)) m).symm
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hW).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _ => hh j)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum _ (fun j _ => spare_pos j) spare_sum) hC

end UniqueCFT.Report.Null
end
