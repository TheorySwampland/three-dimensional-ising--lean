module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSegmentBill
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Assemble any number of adjacent segments. The bound depends on
the velocity discrepancy at a shared endpoint, weighted by the
outgoing tension. No bound on the number of cuts is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ} {F : E → ℝ} {C : ℝ}
    {p : ℕ → E} {W : ℕ → ℕ → E} {t : ℕ → ℕ}

def cutWork (p : ℕ → E) (l : ℕ → ℝ) (t : ℕ → ℕ) (W : ℕ → ℕ → E) (j : ℕ) :=
  let i := t (j+1)
  ⟪l i • (p (i+1)-p i), W j i - W (j+1) i⟫

theorem segment_chain (l : ℕ → ℝ) (ht : StrictMono t) (hn : t (m+1) ≤ n)
    (hW : ∀ j ≤ m, ∀ i ∈ Icc (t j) (t (j+1)), W j i ∈ body F C (p i)) :
    ∃ V : ℕ → E, (∀ i ∈ Icc (t 0) (t (m+1)), V i ∈ body F C (p i)) ∧
      V (t (m+1)) = W m (t (m+1)) ∧
      segmentBill p l n (t 0) (t (m+1)) V =
        (∑ j ∈ range (m+1), segmentBill p l n (t j) (t (j+1)) (W j)) +
          ∑ j ∈ range m, cutWork p l t W j := by
  induction m with
  | zero => exact ⟨W 0,hW 0 le_rfl,rfl,by simp⟩
  | succ m ih =>
    have hc : t (m+1) < t (m+1+1) := ht (Nat.lt_succ_self _)
    have ha := ht.monotone (Nat.zero_le (m+1))
    obtain ⟨V,hV,he,hb⟩ := ih (hc.le.trans hn) (fun j hj => hW j (hj.trans (Nat.le_succ m)))
    refine ⟨sew (t (m+1)) V (W (m+1)),sew_body ha hc.le hV (hW _ le_rfl),?_,?_⟩
    · rw [sew,ite_eq_right hc.not_ge]
    rw [segmentBill_sew p l V _ ha hc hn,he,hb,sum_range_succ _ (m+1),sum_range_succ (cutWork p l t W) m]
    dsimp only [cutWork]
    abel

variable {l r : ℕ → ℝ}

theorem cutWork_le {j : ℕ} (hl : 0 ≤ l (t (j+1)))
    (he : ‖W j (t (j+1))-W (j+1) (t (j+1))‖ ≤ r j) :
    cutWork p l t W j ≤ l (t (j+1)) * ‖p (t (j+1)+1)-p (t (j+1))‖ * r j := by
  unfold cutWork
  dsimp only
  refine (real_inner_le_norm _ _).trans ?_
  rw [norm_smul_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg hl (norm_nonneg _))

theorem segment_chain_le (ht : StrictMono t) (hn : t (m+1) ≤ n)
    (hW : ∀ j ≤ m, ∀ i ∈ Icc (t j) (t (j+1)), W j i ∈ body F C (p i))
    (hl : ∀ i, 0 ≤ l i)
    (he : ∀ j < m, ‖W j (t (j+1))-W (j+1) (t (j+1))‖ ≤ r j) :
    ∃ V : ℕ → E, (∀ i ∈ Icc (t 0) (t (m+1)), V i ∈ body F C (p i)) ∧
      segmentBill p l n (t 0) (t (m+1)) V ≤
        (∑ j ∈ range (m+1), segmentBill p l n (t j) (t (j+1)) (W j)) +
          ∑ j ∈ range m, l (t (j+1)) * ‖p (t (j+1)+1)-p (t (j+1))‖ * r j := by
  obtain ⟨V,hV,_,hb⟩ := segment_chain l ht hn hW
  refine ⟨V,hV,hb.trans_le (add_le_add_right ?_ _)⟩
  exact sum_le_sum fun j hj => cutWork_le (hl _) (he j (mem_range.mp hj))

omit [InnerProductSpace ℝ E] in theorem cut_shared {j : ℕ} {u : E} {s : ℝ}
    (ha : ‖W j (t (j+1))-u‖ ≤ s) (hb : ‖W (j+1) (t (j+1))-u‖ ≤ s) :
    ‖W j (t (j+1))-W (j+1) (t (j+1))‖ ≤ 2*s := by
  have he := norm_sub_le_norm_sub_add_norm_sub (W j (t (j+1))) u (W (j+1) (t (j+1)))
  rw [norm_sub_rev u] at he
  rw [two_mul]
  exact he.trans (add_le_add ha hb)

end UniqueCFT.Rigidity.Velocity.Circuit
end
