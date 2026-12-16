module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep all the intermediate velocities in one prefix. Its
control constants do not involve the terminal depth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {N n : ℕ} {q R δ : ℝ} {K : ℕ → E → Set E}

theorem slopeAt_zero (q R : ℝ) : slopeAt q R 0 = -Real.log R := by
  simp [slopeAt]

theorem slopeAt_succ (q R : ℝ) (i : ℕ) :
    slopeAt q R (i+1) = -Real.log (q^i*R) := by simp only [slopeAt,Nat.add_sub_cancel]

theorem slope_mono (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) : Monotone (slopeAt q R) := by
  intro i j h
  refine neg_le_neg (Real.log_le_log (mul_pos (pow_pos hq.1 _) hR) ?_)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq.1.le hq.2.le (Nat.sub_le_sub_right h _)) hR.le

theorem «prefix» (hN : Nets S N) (hS : Convex ℝ S) (hq : q ∈ Ioo (0:ℝ) 1)
    (hR : 0 < R) (hs : 1 ≤ -Real.log R)
    (hz : ∀ x ∈ S, (-Real.log R) • x ∈ K 0 x)
    (h : ∀ i < n, ∀ x ∈ S, IsClosed (K (i+1) x) ∧ Convex ℝ (K (i+1) x))
    (hf : ∀ i < n, ∀ x ∈ S, ∀ u ∈ K i x, ∃ w, ‖u-w‖ ≤ δ*(q^i*R) ∧
      ∀ y ∈ S, ‖y-x‖ < 5*(q^i*R) → (-Real.log (q^i*R)) • (y-x)+w ∈ K (i+1) y) :
    ∃ U : ℕ → E → E, Tower S N q R δ U n ∧ ∀ x ∈ S, U n x ∈ K n x := by
  have hk (i : ℕ) : 1 ≤ slopeAt q R i :=
    hs.trans ((slopeAt_zero q R).symm.trans_le (slope_mono hq hR (Nat.zero_le i)))
  induction n with
  | zero =>
    refine ⟨fun _ x => (-Real.log R) • x,⟨fun _ _ => rfl,fun _ hi => by omega,?_⟩,hz⟩
    intro i hi x _ y _
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [Increment,slopeAt_zero,← smul_sub,sub_self,norm_zero,lowerAt,
      Finset.range_zero,Finset.sum_empty]
    exact mul_nonneg (by linarith only [hs]) (norm_nonneg _)
  | succ n ih =>
    obtain ⟨U,hU,h₀⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hl : lowerAt N q R δ n ≤ 1/2 :=
      sub_le_self _ (Finset.sum_nonneg fun i _ =>
        charge_nonneg N (zero_lt_one.trans_le (hk _)) _)
    have he : FitsFive (K (n+1)) S (q^n*R) (slopeAt q R (n+1)) δ (U n) := by
      rw [slopeAt_succ]
      exact fun x hx => hf n (Nat.lt_succ_self _) x hx _ (h₀ x hx)
    obtain ⟨W,hW,hw⟩ := quadratic hN hS (hk (n+1)) (slope_mono hq hR (Nat.le_succ n))
      hl (mul_pos (pow_pos hq.1 n) hR) (fun x hx => (h n (Nat.lt_succ_self _) x hx).1)
      (fun x hx => (h n (Nat.lt_succ_self _) x hx).2) he (hU.incr n le_rfl)
    let P := fun i => if i ≤ n then U i else W
    have hm (i) (hi : i ≤ n) : P i = U i := ite_eq_left hi
    have hn : P (n+1) = W := ite_eq_right (Nat.not_succ_le_self n)
    refine ⟨P,⟨?_,?_,?_⟩,fun x hx => by rw [hn]; exact (hW x hx).1⟩
    · rw [hm 0 (Nat.zero_le n)]
      exact hU.start
    · intro i hi x hx
      rw [hm i (Nat.le_of_lt_succ hi)]
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | ht
      · rw [hn]
        exact (hW x hx).2
      rw [hm (i+1) ht]
      exact hU.move i ht x hx
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [hn,show lowerAt N q R δ (n+1) =
        lowerAt N q R δ n-charge N (slopeAt q R (n+1)) δ by
          rw [lowerAt,lowerAt,Finset.sum_range_succ,← sub_sub]]
      exact hw
    rw [hm i (Nat.le_of_lt_succ hi)]
    exact hU.incr i (Nat.le_of_lt_succ hi)

end UniqueCFT.Rigidity.Velocity.Pass
end
