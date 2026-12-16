module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCurrent
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Restrict a path to an interval of edges. The endpoint charges are
the outgoing and incoming tensions of that interval. When two adjacent
intervals are rejoined, these charges give the original vertex charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c i n : ℕ}

def segmentRate (l : ℕ → ℝ) (a b k : ℕ) : ℝ := if a ≤ k ∧ k < b then l k else 0

theorem segmentRate_zero (l : ℕ → ℝ) (a : ℕ) (hb : b ≤ n) :
    segmentRate l a b n = 0 := ite_eq_right fun h => h.2.not_ge hb

theorem segmentRate_add (l : ℕ → ℝ) (ha : a ≤ c) (hb : c ≤ b) (k : ℕ) :
    segmentRate l a c k + segmentRate l c b k = segmentRate l a b k := by
  unfold segmentRate
  split_ifs <;> first | omega | exact zero_add _ | exact add_zero _

def segment (p : ℕ → E) (l : ℕ → ℝ) (a b k : ℕ) : E :=
  segmentRate l a b k • (p (k+1)-p k) - segmentRate l a b (k-1) • (p k-p (k-1))

theorem segment_sum (p : ℕ → E) (l : ℕ → ℝ) (a b k : ℕ) :
    ∑ i ∈ range (k+1), segment p l a b i = segmentRate l a b k • (p (k+1)-p k) := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [sum_range_succ,ih,segment,Nat.succ_sub_one]
    abel

theorem segment_center_sum (p : ℕ → E) (o : E) (l : ℕ → ℝ) (a b k : ℕ) :
    ∑ i ∈ range (k+1), segment p l a b i =
      segmentRate l a b k • ((p (k+1)-o)-(p k-o)) := by
  rw [segment_sum,sub_sub_sub_cancel_right]

theorem segment_add (p : ℕ → E) (l : ℕ → ℝ) (ha : a ≤ c) (hb : c ≤ b) :
    segment p l a c + segment p l c b = segment p l a b := by
  funext k
  rw [Pi.add_apply,segment,segment,segment,←add_sub_add_comm,←add_smul,←add_smul,
    segmentRate_add l ha hb,segmentRate_add l ha hb]

theorem segment_left (p : ℕ → E) (l : ℕ → ℝ) (ha : a < b) :
    segment p l a b a = l a • (p (a+1)-p a) := by
  by_cases hz : a = 0
  · subst a
    simp [segment,segmentRate,ha]
  rw [segment,segmentRate,segmentRate,ite_eq_left ⟨le_rfl,ha⟩,ite_eq_right (by omega),
    zero_smul,sub_zero]

theorem segment_right (p : ℕ → E) (l : ℕ → ℝ) (ha : a < b) :
    segment p l a b b = -(l (b-1) • (p b-p (b-1))) := by
  rw [segment,segmentRate_zero l a le_rfl,segmentRate,ite_eq_left (by omega),
    zero_smul,zero_sub]

theorem segment_outside (p : ℕ → E) (l : ℕ → ℝ) (h : i < a ∨ b < i) :
    segment p l a b i = 0 := by
  rw [segment,segmentRate,segmentRate,ite_eq_right (by omega),ite_eq_right (by omega),
    zero_smul,zero_smul,sub_zero]

section

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem fare_segment (p : ℕ → Y) (o : Y) {l : ℕ → ℝ}
    (hℓ : ∀ i, 0 ≤ l i) (a : ℕ) (hb : b ≤ n) :
    fare (fun k => p k-o) (segment p l a b) n =
      ∑ k ∈ Ico a b, l k * ‖p (k+1)-p k‖^2 := by
  have he : Ico a b = (range n).filter (fun i => a ≤ i ∧ i < b) := by
    ext
    simp only [mem_filter,mem_Ico,mem_range]
    omega
  rw [fare,he,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [segment_sum,sub_sub_sub_cancel_right,segmentRate]
  split
  · rw [norm_smul_of_nonneg (hℓ k)]
    ring
  rw [zero_smul,norm_zero,mul_zero]

variable [FiniteDimensional ℝ Y]

theorem segment_inner (F : Y → ℝ) (p : ℕ → Y) (l u w : ℕ → ℝ) (ha : a < i) (hb : i < b) :
    segment p l a b i = current F p l u w i := by
  rw [segment,segmentRate,segmentRate,ite_eq_left ⟨ha.le,hb⟩,ite_eq_left (by omega),
    current,force,ite_eq_right (by omega)]
  abel

theorem segment_whole (F : Y → ℝ) (p : ℕ → Y) (l u w : ℕ → ℝ)
    (hn : l n = 0) (hi : i ≤ n) : segment p l 0 n i = current F p l u w i := by
  have he (k : ℕ) (hk : k ≤ n) : segmentRate l 0 n k = l k := by
    rcases hk.eq_or_lt with h|h
    · rw [h,segmentRate_zero l _ le_rfl,hn]
    exact ite_eq_left ⟨Nat.zero_le _,h⟩
  rw [segment,he _ hi,he _ (by omega),current,force]
  by_cases h : i = 0
  · subst i
    simp only [Nat.zero_sub,sub_self,smul_zero,ite_true]
    abel
  rw [ite_eq_right h]
  abel

end

end UniqueCFT.Rigidity.Velocity.Circuit
end
