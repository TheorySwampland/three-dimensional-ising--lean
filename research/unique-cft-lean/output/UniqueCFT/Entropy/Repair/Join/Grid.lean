module

public import UniqueCFT.Entropy.Repair.Join.Arc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cover an entire directed half-arc by a fixed finite number of
translated windows. The mark depends on the multiplier and the repair
aperture, not on the sampled shoulder angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Half

open Geometry Geometry.FourArc MeasureTheory Set

def step (c a : ℝ) := a/(32*c)
def count (c : ℝ) := ⌈512*c⌉₊

variable (h : Half) {a c β : ℝ}

def mark (c : ℝ) (i : ℕ) (a : ℝ) :=
  min (((i:ℝ)+1)*step c a) (h.length a/2)

def cut (c a β : ℝ) (i : ℕ) :=
  min (β/2 + (i:ℝ)*step c a) (h.length a/2)

theorem mark_mem (hc : 1 ≤ c) (i : ℕ) (a : ℝ) (ho : Ordered a) :
    h.mark c i a ∈ Icc 0 (h.length a/2) := by
  have hh : 0 < step c a := div_pos ho.pos (mul_pos (by norm_num) (zero_lt_one.trans_le hc))
  have hu : 0 ≤ h.length a := abs_nonneg _
  exact ⟨le_min (by positivity) (by positivity),min_le_right _ _⟩

theorem mark_aligned (hm : h.Matched) (hc : 1 ≤ c) (i : ℕ) :
    Aligned (h.link (h.mark c i)) :=
  h.aligned hm (h.mark_mem hc i)

theorem start_cut (hs : h.Sized) (ha : Tiny a) (hb : β ≤ a) :
    h.cut c a β 0 = β/2 := by
  rw [cut,Nat.cast_zero,zero_mul,add_zero,min_eq_left]
  linarith only [(hs a ha).1,hb,ha.pos]

theorem end_cut (hs : h.Sized) (ha : Tiny a) (hb : 0 < β) (hc : 1 ≤ c) :
    h.cut c a β (count c) = h.length a/2 := by
  have hp := zero_lt_one.trans_le hc
  have hv : 0 ≤ step c a := div_nonneg ha.pos.le (by positivity)
  have hu := mul_le_mul_of_nonneg_right (Nat.le_ceil (512*c)) hv
  have hi : 512*c*step c a = 16*a := by
    rw [step]
    field_simp
    ring
  rw [cut,count,min_eq_right]
  linarith only [hu,hi,(hs a ha).2,hb]

theorem cut_cases (ha : 0 < a) (hb : 0 < β) (hc : 1 ≤ c) (he : a ≤ 4*c*β) (i : ℕ) :
    h.cut c a β i = h.cut c a β (i+1) ∨
      ∃ x y : ℝ, 3*β/8 ≤ x ∧ y ≤ β/2 ∧ x ≤ y ∧
        h.cut c a β i = h.mark c i a+x ∧ h.cut c a β (i+1) = h.mark c i a+y := by
  have hp := zero_lt_one.trans_le hc
  have hd : 0 < step c a := div_pos ha (by positivity)
  have hs : step c a ≤ β/8 := by
    rw [step,div_le_iff₀ (by positivity : (0:ℝ) < 32*c)]
    linarith only [he]
  rw [cut,cut,Nat.cast_add,Nat.cast_one]
  rcases le_or_gt (h.length a/2) (β/2+(i:ℝ)*step c a) with hu|hu
  · left
    rw [min_eq_right hu,min_eq_right (by linarith only [hu,hd])]
  have hm : h.mark c i a = ((i:ℝ)+1)*step c a := by
    rw [mark,min_eq_left (by linarith only [hu,hs,hb])]
  let v := min (β/2+((i:ℝ)+1)*step c a) (h.length a/2)
  have hv : β/2+(i:ℝ)*step c a ≤ v :=
    le_min (by linarith only [hd]) hu.le
  have hw : v ≤ β/2+((i:ℝ)+1)*step c a := min_le_left _ _
  right
  rw [min_eq_left hu.le]
  exact ⟨β/2-step c a,v-h.mark c i a,by linarith only [hs],by linarith only [hm,hw],
    by linarith only [hm,hv],by rw [hm]; ring, (add_sub_cancel _ _).symm⟩

end UniqueCFT.Entropy.Repair.Join.Half
end
