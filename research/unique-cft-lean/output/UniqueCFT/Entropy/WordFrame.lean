module

public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Integer coordinates of binary pulse words

True and false denote the two opposite pulses. A word with coordinates
`(n,b,c)` reaches the frame `(nh, bd, chd)` for fixed steps `h,d`.
The third coordinate of concatenation has a cross term `2 b n'`.
-/

@[expose] public section
namespace UniqueCFT.Entropy

abbrev PulseWord := List Bool

namespace PulseWord

def xy : PulseWord := [true, false]
def yx : PulseWord := [false, true]

def X (s : ℕ) : PulseWord := List.replicate s true
def Y (t : ℕ) : PulseWord := List.replicate t false

def charge (w : PulseWord) : ℤ := w.count true - (w.count false : ℤ)

def sign (i : Bool) : ℤ := if i then 1 else -1

/-- Each pulse contributes its sign with weight one plus twice the
number of later pulses. -/
def area : PulseWord → ℤ
  | [] => 0
  | i :: w => area w + sign i * (1 + 2 * (w.length : ℤ))

@[simp] theorem charge_nil : charge [] = 0 := by decide

theorem charge_cons (i : Bool) (w : PulseWord) :
    charge (i :: w) = charge w + sign i := by
  cases i <;> simp [charge, sign] <;> ring

@[simp] theorem charge_append (u v : PulseWord) :
    charge (u ++ v) = charge u + charge v := by
  simp [charge]
  ring

@[simp] theorem charge_reverse (w : PulseWord) : charge w.reverse = charge w := by
  simp [charge]

theorem area_append (u v : PulseWord) :
    area (u ++ v) = area u + area v + 2 * charge u * v.length := by
  induction u with
  | nil => simp [area]
  | cons i u ih =>
    simp only [List.cons_append, area, ih, charge_cons, List.length_append, Nat.cast_add]
    ring

theorem area_reverse (w : PulseWord) :
    area w.reverse = 2 * charge w * w.length - area w := by
  induction w with
  | nil => simp [area]
  | cons i w ih =>
    rw [List.reverse_cons, area_append, ih, charge_reverse]
    simp [area, charge_cons]
    ring

/-- The coordinates that have to agree in a local replacement. -/
structure Same (p q : PulseWord) : Prop where
  length : p.length = q.length
  charge : PulseWord.charge p = PulseWord.charge q
  area : PulseWord.area p = PulseWord.area q

variable {p q r : PulseWord}

theorem Same.trans (h : Same p q) (k : Same q r) : Same p r :=
  ⟨h.length.trans k.length, h.charge.trans k.charge, h.area.trans k.area⟩

theorem Same.wrap (h : Same p q) (u v : PulseWord) :
    Same (u ++ p ++ v) (u ++ q ++ v) := by
  constructor <;> simp [area_append, h.length, h.charge, h.area]

/-- Two opposite adjacent swaps preserve the whole endpoint even when the
intervening word has nonzero charge. -/
theorem same_pair (w : PulseWord) :
    Same (xy ++ w ++ yx) (yx ++ w ++ xy) := by
  have hc : charge xy = 0 := by decide
  have hd : charge yx = 0 := by decide
  have hl : xy.length = yx.length := by decide
  constructor <;> simp [area_append, hc, hd, hl]
  ring

/-- The endpoint is a pure horizontal translation. -/
def Pure (w : PulseWord) : Prop := charge w = 0 ∧ area w = 0

theorem Same.pure (h : Same p q) (hp : Pure p) : Pure q :=
  ⟨h.charge.symm.trans hp.1, h.area.symm.trans hp.2⟩

def mirror (w : PulseWord) : PulseWord := w ++ w.reverse

theorem pure_mirror (w : PulseWord) (hw : charge w = 0) : Pure (mirror w) := by
  simp [Pure, mirror, area_append, area_reverse, hw]

/-- A balancing prefix determined by counts alone, empty for balanced words. -/
def pad (w : PulseWord) : PulseWord :=
  X (w.count false - w.count true) ++ Y (w.count true - w.count false)

theorem pad_eq_nil (h : charge p = 0) : pad p = [] := by
  have he : p.count true = p.count false := by unfold charge at h; omega
  simp [pad, he, X, Y]

theorem charge_pad (w : PulseWord) : charge (pad w ++ w) = 0 := by
  simp [pad, X, Y, charge, List.count_replicate]
  omega

theorem pure_complete (w : PulseWord) : Pure (mirror (pad w ++ w)) :=
  pure_mirror _ (charge_pad w)

/-- The only nontrivial transposition of binary letters is `xy ↔ yx`. -/
theorem eq_of_counts {α : Sort*} (f : PulseWord → α)
    (hs : ∀ u v, f (u ++ xy ++ v) = f (u ++ yx ++ v))
    (hx : p.count true = q.count true) (hy : p.count false = q.count false) :
    f p = f q := by
  have hp : p.Perm q := List.perm_iff_count.mpr (by rintro (_ | _); exact hy; exact hx)
  suffices ∀ u : PulseWord, f (u ++ p) = f (u ++ q) by
    simpa using this []
  clear hx hy
  induction hp with
  | nil => intro u; rfl
  | cons i _ ih =>
    intro u
    simpa using ih (u ++ [i])
  | swap i j w =>
    intro u
    cases i <;> cases j
    · rfl
    · simpa [xy, yx] using hs u w
    · simpa [xy, yx] using (hs u w).symm
    · rfl
  | trans _ _ ih₁ ih₂ =>
    intro u
    exact (ih₁ u).trans (ih₂ u)

end PulseWord
end UniqueCFT.Entropy
