module

public import StressTensor.IsingIII.Conservation.Definition
import Mathlib.Data.Finset.Max

/-! # Short intervals on a periodic coordinate -/

@[expose] public section
namespace StressTensor.IsingIII.Conservation

variable {N r k m : ℕ} {a b c d : ZMod N}

/-- At most `r` steps in either direction on the cycle. -/
def Near (r : ℕ) (a b : ZMod N) : Prop :=
  ∃ k : ℕ, k ≤ r ∧ (b = a + k ∨ a = b + k)

theorem Near.refl (a : ZMod N) (r : ℕ) : Near r a a :=
  ⟨0, Nat.zero_le _, Or.inl (by simp)⟩

theorem Near.symm (h : Near r a b) : Near r b a := by
  obtain ⟨j, hj, he⟩ := h
  exact ⟨j, hj, he.symm⟩

theorem near_of_arc (ha : a ∈ arc c r) (hb : b ∈ arc c r) : Near r a b := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  rcases le_total i j with he | he
  · exact ⟨j - i, by omega, Or.inl (by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le he])⟩
  · exact ⟨i - j, by omega, Or.inr (by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le he])⟩

private theorem not_near_forward (hN : 4 * (r + 3) < N) (hkm : k < m) (hm : m ≤ r + 2)
    (he : b = a + m) : ¬ Near k a b := by
  rintro ⟨j, hj, hj' | hj'⟩
  · have hv := congrArg ZMod.val (add_left_cancel (he.symm.trans hj'))
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  · rw [he, add_assoc, ← Nat.cast_add] at hj'
    have hv := congrArg ZMod.val (add_left_cancel ((add_zero a).trans hj'))
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
    omega

/-- The reverse route around the cycle cannot shorten this displacement. -/
theorem not_near_of_step (hN : 4 * (r + 3) < N) (hkm : k < m) (hm : m ≤ r + 2)
    (hd : d = 1 ∨ d = -1) (he : b = a + m * d) : ¬ Near k a b := by
  rcases hd with rfl | rfl
  · rw [mul_one] at he
    exact not_near_forward hN hkm hm he
  · rw [mul_neg_one, ← sub_eq_add_neg] at he
    exact fun hn => not_near_forward hN hkm hm (eq_sub_iff_add_eq.mp he).symm hn.symm

private theorem centered_arc (h : Near r a b) : b ∈ arc (a - (r : ZMod N)) (2 * r) := by
  obtain ⟨j, hj, he | he⟩ := h
  · exact ⟨r + j, by omega, by rw [he, Nat.cast_add, ← add_assoc, sub_add_cancel]⟩
  · exact ⟨r - j, by omega, by
      rw [Nat.cast_sub hj, ← add_sub_assoc, sub_add_cancel, he, add_sub_cancel_right]⟩

/-- Lift the row set to offsets from `a - r`. The maximal offset remains
below the period even after the next two steps. -/
theorem highest_row (hN : 4 * (r + 3) < N) {S : Set (ZMod N)} (hne : S.Nonempty)
    (hs : ∀ b ∈ S, Near r a b) : ∃ b ∈ S, b + 1 ∉ S ∧ b + 1 + 1 ∉ S := by
  classical
  let T := (Finset.range (2 * r + 1)).filter fun (j : ℕ) =>
    a - (r : ZMod N) + (j : ZMod N) ∈ S
  have hT : T.Nonempty := by
    obtain ⟨b, hb⟩ := hne
    obtain ⟨j, hj, he⟩ := centered_arc (hs b hb)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he ▸ hb⟩⟩
  obtain ⟨i, hi, hm⟩ := T.exists_max_image id hT
  obtain ⟨hri, hsi⟩ := Finset.mem_filter.mp hi
  have hli := Finset.mem_range.mp hri
  have absent (t : ℕ) (ht : 0 < t) (ht' : t ≤ 2) :
      a - (r : ZMod N) + (i : ZMod N) + (t : ZMod N) ∉ S := by
    intro hb
    obtain ⟨j, hj, he⟩ := centered_arc (hs _ hb)
    have hji : j ≤ i :=
      hm j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he ▸ hb⟩)
    rw [add_assoc, ← Nat.cast_add] at he
    have hv := congrArg ZMod.val (add_left_cancel he)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  refine ⟨_, hsi, ?_, ?_⟩
  · simpa only [Nat.cast_one] using absent 1 (by omega) (by omega)
  · simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using absent (1 + 1) (by omega) (by omega)

end StressTensor.IsingIII.Conservation
