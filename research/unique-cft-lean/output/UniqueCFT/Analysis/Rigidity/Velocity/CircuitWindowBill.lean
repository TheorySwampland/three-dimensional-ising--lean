module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSegmentChain
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitWindow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge a cut to the last edge of the preceding segment.
Agreement of the two endpoint velocities is needed only to the
scale of the window. All internal choices remain independent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n a b c m : ℕ} {t : ℕ → ℕ} {l g : ℕ → ℝ} {F : E → ℝ} {C e : ℝ}
    {p A : ℕ → E} {W : ℕ → ℕ → E}

def spliceAt (c : ℕ) (V W : ℕ → E) (i : ℕ) := if i < c then V i else W i

theorem splice_bill (p : ℕ → E) (V W : ℕ → E)
    (ha : a < c) (hb : c ≤ b) (hn : b ≤ n) (hl : 0 ≤ l (c-1))
    (he : ‖V c-W c‖ ≤ e) :
    segmentBill p l n a b (spliceAt c V W) ≤
      segmentBill p l n a c V + segmentBill p l n c b W +
        e * (l (c-1) * ‖p c-p (c-1)‖) := by
  have h (i : ℕ) :
      ⟪segment p l a b i,spliceAt c V W i⟫ =
        ⟪segment p l a c i,V i⟫ + ⟪segment p l c b i,W i⟫ +
          (if c = i then ⟪l (c-1) • (p c-p (c-1)),V c-W c⟫ else 0) := by
    rw [← segment_add p l ha.le hb,Pi.add_apply,inner_add_left,spliceAt]
    rcases lt_trichotomy i c with ht|rfl|ht
    · rw [ite_eq_left ht,ite_eq_right ht.ne',segment_outside p l (Or.inl ht),
        inner_zero_left,inner_zero_left,add_zero,add_zero]
    · rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,segment_right p l ha,inner_sub_right,
        inner_neg_left,inner_neg_left]
      abel
    rw [ite_eq_right ht.asymm,ite_eq_right ht.ne,segment_outside p l (Or.inr ht),
      inner_zero_left,inner_zero_left,add_zero]
  have hc : c ∈ range (n+1) := mem_range.mpr (by omega)
  unfold segmentBill
  rw [sum_congr rfl (fun i _ => h i),sum_add_distrib,sum_add_distrib,sum_ite_eq,
    ite_eq_left hc,mul_comm e]
  refine add_le_add_right ((real_inner_le_norm _ _).trans ?_) _
  rw [norm_smul_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg hl (norm_nonneg _))

theorem splice_chain (ht : StrictMono t) (hn : t (m+1) ≤ n) (hl : ∀ i, 0 ≤ l i)
    (hW : ∀ j ≤ m, ∀ i ∈ Icc (t j) (t (j+1)), W j i ∈ body F C (p i))
    (hg : ∀ j ≤ m, segmentBill p l n (t j) (t (j+1)) (W j) ≤ span g (t j) (t (j+1)))
    (he : ∀ j < m, ‖W j (t (j+1))-W (j+1) (t (j+1))‖ ≤ e) :
    ∃ V : ℕ → E, (∀ i ∈ Icc (t 0) (t (m+1)), V i ∈ body F C (p i)) ∧
      V (t (m+1)) = W m (t (m+1)) ∧
      segmentBill p l n (t 0) (t (m+1)) V ≤ span g (t 0) (t (m+1)) +
        e * ∑ j ∈ range m, l (t (j+1)-1)*‖p (t (j+1))-p (t (j+1)-1)‖ := by
  induction m with
  | zero => exact ⟨W 0,hW 0 le_rfl,rfl,by simpa using hg 0 le_rfl⟩
  | succ m ih =>
    have hc := ht (Nat.lt_succ_self (m+1))
    have ha := ht (Nat.succ_pos m)
    obtain ⟨V,hV,hc',hb⟩ := ih (hc.le.trans hn) (fun j hj => hW j (hj.trans (Nat.le_succ m)))
      (fun j hj => hg j (hj.trans (Nat.le_succ m))) (fun j hj => he j (Nat.lt_succ_of_lt hj))
    refine ⟨spliceAt (t (m+1)) V (W (m+1)),?_,?_,?_⟩
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      rcases lt_or_ge i (t (m+1)) with h|h
      · rw [spliceAt,ite_eq_left h]
        exact hV i (mem_Icc.mpr ⟨h₁,h.le⟩)
      rw [spliceAt,ite_eq_right h.not_gt]
      exact hW _ le_rfl _ (mem_Icc.mpr ⟨h,h₂⟩)
    · rw [spliceAt,ite_eq_right hc.asymm]
    have h₁ : ‖V (t (m+1))-W (m+1) (t (m+1))‖ ≤ e := by rw [hc']; exact he m (Nat.lt_succ_self _)
    refine (splice_bill p V _ ha hc.le hn (hl _) h₁).trans ?_
    rw [←span_add g ha.le hc.le,sum_range_succ,mul_add]
    linarith only [hb,hg (m+1) le_rfl]

end UniqueCFT.Rigidity.Velocity.Circuit
end
