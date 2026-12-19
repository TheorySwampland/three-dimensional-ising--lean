module

public import StressTensor.IsingIII.Conservation.Basic
import Mathlib.Tactic.Ring

/-! # Exterior spin variation

Changing the common spin of two configurations sees just the incident
bonds. If the configurations agree at three of the four neighbours, the
remaining bond detects exactly whether the fourth spin changes.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

variable {N : ℕ} {β : ℝ}

@[simp] theorem spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

theorem spin_ne_zero (b : Bool) : spin b ≠ 0 := by cases b <;> simp [spin]

theorem spin_injective : Function.Injective spin := by
  intro a b
  cases a <;> cases b <;> norm_num [spin]

theorem ratio_ne [NeZero N] (β : ℝ) (x y : Cfg (Site N)) : ratio β x y ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

/-- The contribution of an edge from a common spin at `i` to `j`. -/
def link (β : ℝ) (i j : Site N) (x y : Cfg (Site N)) : ℂ :=
  (Real.exp (-2 * β * spin (x i) * (spin (x j) - spin (y j))) : ℂ)

theorem link_ne (β : ℝ) (i j : Site N) (x y : Cfg (Site N)) :
    link β i j x y ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

theorem link_eq_one_iff (hβ : β ≠ 0) (i j : Site N) (x y : Cfg (Site N)) :
    link β i j x y = 1 ↔ x j = y j := by
  rw [link, Complex.ofReal_eq_one, Real.exp_eq_one_iff, mul_eq_zero,
    or_iff_right (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (spin_ne_zero _)),
    sub_eq_zero, spin_injective.eq_iff]

theorem link_flip {i j t : Site N} (hi : i ≠ t) (hj : j ≠ t) (x y : Cfg (Site N)) :
    link β i j (flip t x) (flip t y) = link β i j x y := by
  simp [link, hi, hj]

variable [NeZero N]

private theorem bond_delta (v : Site N) (hv : v ≠ 0) (i : Site N) (x : Cfg (Site N)) :
    (∑ p, spin (flip i x p) * spin (flip i x (p + v))) -
      (∑ p, spin (x p) * spin (x (p + v))) =
        -2 * spin (x i) * (spin (x (i + v)) + spin (x (i - v))) := by
  rw [← Finset.sum_sub_distrib]
  have h : ∀ p : Site N,
      spin (flip i x p) * spin (flip i x (p + v)) - spin (x p) * spin (x (p + v)) =
      (if i = p then -2 * spin (x i) * spin (x (i + v)) else 0) +
      (if i - v = p then -2 * spin (x i) * spin (x (i - v)) else 0) := by
    intro p
    by_cases hp : p = i
    · subst p
      have hne : i - v ≠ i := by simpa using hv
      simp [hne, add_ne_left.mpr hv]
      ring
    by_cases he : i - v = p
    · subst p
      simp [hp, Ne.symm hp]
      ring
    have hne : p + v ≠ i := fun heq => he (sub_eq_iff_eq_add.mpr heq.symm)
    simp [hp, Ne.symm hp, he, hne]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq]
  ring

def nearSum (i : Site N) (x : Cfg (Site N)) : ℝ :=
  spin (x (i + (1, 0))) + spin (x (i - (1, 0))) +
    (spin (x (i + (0, 1))) + spin (x (i - (0, 1))))

theorem energy_flip (hN : 1 < N) (i : Site N) (x : Cfg (Site N)) :
    energy (flip i x) - energy x = -2 * spin (x i) * nearSum i x := by
  let : Fact (1 < N) := ⟨hN⟩
  have hx := bond_delta (N := N) (1, 0) (by simp) i x
  have hy := bond_delta (N := N) (0, 1) (by simp) i x
  unfold energy nearSum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add (-2 * spin (x i)), ← hx, ← hy]
  ring

private theorem ratio_incident (hN : 1 < N) {i j : Site N} {x y : Cfg (Site N)}
    (hi : x i = y i) (hs : nearSum i x - nearSum i y = spin (x j) - spin (y j)) :
    ratio β (flip i x) (flip i y) = link β i j x y * ratio β x y := by
  rw [ratio, ratio, link, ← Complex.ofReal_mul, ← Real.exp_add, ← hs]
  congr 2
  have hx := eq_add_of_sub_eq (energy_flip hN i x)
  have hy := eq_add_of_sub_eq (energy_flip hN i y)
  rw [hx, hy, hi]
  ring

/-- Variation in a horizontal direction of either sign. -/
theorem ratio_horizontal (hN : 1 < N) {i : Site N} {d : ZMod N}
    (hd : d = 1 ∨ d = -1) {x y : Cfg (Site N)} (hi : x i = y i)
    (hb : x (i - (d, 0)) = y (i - (d, 0)))
    (hu : x (i + (0, 1)) = y (i + (0, 1)))
    (hl : x (i - (0, 1)) = y (i - (0, 1))) :
    ratio β (flip i x) (flip i y) = link β i (i + (d, 0)) x y * ratio β x y := by
  apply ratio_incident hN hi
  unfold nearSum
  rcases hd with rfl | rfl
  · rw [hb, hu, hl]
    ring
  · have hv : ((-1, 0) : Site N) = -(1, 0) := by simp
    rw [hv, sub_neg_eq_add] at hb
    rw [hv, ← sub_eq_add_neg, hb, hu, hl]
    ring

/-- Detect a difference one row below a common exterior site. -/
theorem ratio_vertical (hN : 1 < N) {i : Site N} {x y : Cfg (Site N)} (hi : x i = y i)
    (hr : x (i + (1, 0)) = y (i + (1, 0)))
    (hl : x (i - (1, 0)) = y (i - (1, 0)))
    (hu : x (i + (0, 1)) = y (i + (0, 1))) :
    ratio β (flip i x) (flip i y) = link β i (i - (0, 1)) x y * ratio β x y := by
  apply ratio_incident hN hi
  unfold nearSum
  rw [hr, hl, hu]
  ring

end StressTensor.IsingIII.Conservation
