module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSegment
public import UniqueCFT.Analysis.Rigidity.Velocity.Refine
import Mathlib.Tactic.Abel

/-! The discrepancy at a segment boundary is tested by just the
first tension of the right segment. The velocities on the left
and right may be chosen independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c n : ℕ} {F : E → ℝ} {C : ℝ}

def segmentBill (p : ℕ → E) (l : ℕ → ℝ) (n a b : ℕ) (V : ℕ → E) : ℝ :=
  ∑ i ∈ range (n+1), ⟪segment p l a b i,V i⟫

def sew (c : ℕ) (V W : ℕ → E) (i : ℕ) := if i ≤ c then V i else W i

theorem segmentBill_sew (p : ℕ → E) (l : ℕ → ℝ) (V W : ℕ → E)
    (ha : a ≤ c) (hb : c < b) (hn : b ≤ n) :
    segmentBill p l n a b (sew c V W) =
      segmentBill p l n a c V + segmentBill p l n c b W +
        ⟪l c • (p (c+1)-p c),V c-W c⟫ := by
  have h (i : ℕ) :
      ⟪segment p l a b i,sew c V W i⟫ =
        ⟪segment p l a c i,V i⟫ + ⟪segment p l c b i,W i⟫ +
          (if c = i then ⟪l c • (p (c+1)-p c),V c-W c⟫ else 0) := by
    rw [← segment_add p l ha hb.le,Pi.add_apply,inner_add_left,sew]
    rcases lt_trichotomy i c with ht|rfl|ht
    · rw [ite_eq_left ht.le,ite_eq_right ht.ne',segment_outside p l (Or.inl ht),
        inner_zero_left,inner_zero_left,add_zero,add_zero]
    · rw [ite_eq_left le_rfl,ite_eq_left rfl,segment_left p l hb,inner_sub_right]
      abel
    rw [ite_eq_right ht.not_ge,ite_eq_right ht.ne,segment_outside p l (Or.inr ht),
      inner_zero_left,inner_zero_left,add_zero]
  have hc : c ∈ range (n+1) := mem_range.mpr (by omega)
  unfold segmentBill
  rw [sum_congr rfl (fun i _ => h i),sum_add_distrib,sum_add_distrib,sum_ite_eq,
    ite_eq_left hc]

theorem segmentBill_sew_le (p : ℕ → E) (l : ℕ → ℝ) (V W : ℕ → E)
    (ha : a ≤ c) (hb : c < b) (hn : b ≤ n) (hl : 0 ≤ l c) :
    segmentBill p l n a b (sew c V W) ≤
      segmentBill p l n a c V + segmentBill p l n c b W +
        l c * ‖p (c+1)-p c‖ * ‖V c-W c‖ := by
  rw [segmentBill_sew p l V W ha hb hn]
  refine add_le_add_right ?_ _
  simpa only [norm_smul_of_nonneg hl] using
    real_inner_le_norm (l c • (p (c+1)-p c)) (V c-W c)

theorem sew_body {p V W : ℕ → E} (_ha : a ≤ c) (_hb : c ≤ b)
    (hV : ∀ i ∈ Icc a c, V i ∈ body F C (p i))
    (hW : ∀ i ∈ Icc c b, W i ∈ body F C (p i)) :
    ∀ i ∈ Icc a b, sew c V W i ∈ body F C (p i) := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  by_cases ht : i ≤ c
  · rw [sew,ite_eq_left ht]
    exact hV i (mem_Icc.mpr ⟨h₁,ht⟩)
  rw [sew,ite_eq_right ht]
  exact hW i (mem_Icc.mpr ⟨le_of_not_ge ht,h₂⟩)

variable [FiniteDimensional ℝ E]

theorem segmentBill_whole (F : E → ℝ) (p : ℕ → E) (l u w : ℕ → ℝ)
    (V : ℕ → E) (hn : l n = 0) :
    segmentBill p l n 0 n V = ∑ i ∈ range (n+1), ⟪current F p l u w i,V i⟫ :=
  sum_congr rfl fun i hi => by rw [segment_whole F p l u w hn (Nat.le_of_lt_succ (mem_range.mp hi))]

end UniqueCFT.Rigidity.Velocity.Circuit
end
