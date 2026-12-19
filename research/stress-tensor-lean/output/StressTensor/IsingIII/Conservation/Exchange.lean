module

public import StressTensor.IsingIII.Conservation.Probe
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The four entries at the two exterior sites

Only two spins are varied. Applying the vanishing mixed difference to
both transfer pictures gives an identity between first differences.
When the incoming difference is nonzero, so is the outgoing one, and
the two newly exposed interior spins must both be flipped.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

theorem four_entries {m a b q f f₁ f₂ f₁₂ g g₁ g₂ g₁₂ : ℂ}
    (hf : f₁₂ - f₂ = f₁ - f) (hg : g₁₂ - g₂ = g₁ - g)
    (e : m * f = q * g) (e₁ : a * m * f₁ = q * g₁) (e₂ : b * m * f₂ = q * g₂)
    (e₁₂ : a * (b * m) * f₁₂ = q * g₁₂) :
    m * (a * (b - 1) * (f₁ - f)) = (1 - a) * (q * (g₂ - g)) := by
  linear_combination e₁₂ - e₁ - a * e₂ + a * e + q * hg - a * b * m * hf

variable {N k : ℕ} {i j u : Site N} {d : ZMod N}

def advance (d : ZMod N) (i : Site N) : Site N := i + (d, 0)

@[simp] theorem advance_fst (d : ZMod N) (i : Site N) : (advance d i).1 = i.1 + d := rfl

@[simp] theorem advance_snd (d : ZMod N) (i : Site N) : (advance d i).2 = i.2 := by
  simp [advance]

theorem Span.shift (s : Span k d i j) : Span k d (advance d i) (advance d j) :=
  s.move d

theorem Span.gap (s : Span k d i j) (hN : 4 * (k + 3) < N) :
    ¬ Near k i.1 (advance d j).1 :=
  s.rev.outside hN (t := advance d j) (Or.inl (by simp))

theorem Span.gap_ne (s : Span k d i j) (hN : 4 * (k + 3) < N) (hu : u.1 = i.1) :
    u ≠ advance d j := by
  intro e
  apply s.gap hN
  rw [← e, hu]
  exact Near.refl _ _

theorem Span.before_ne (s : Span k d i j) (hN : 4 * (k + 3) < N) :
    i - (d, 0) ≠ advance d j := by
  intro e
  have he : i.1 - d = j.1 + d := congrArg Prod.fst e
  have h : j.1 = i.1 - d - d := by rw [he, add_sub_cancel_right]
  exact s.outside hN (t := j) (Or.inr h) (Near.refl _ _)

variable [NeZero N] {Q R : Op (Site N)} {β h : ℝ} {q : ℂ} {x y : Cfg (Site N)}

private theorem left_edge (b : Band β h q k Q R) (s : Span k d i j) (hk : 0 < k)
    (w : Hit i j Q x y) :
    ratio β (flip i x) (flip i y) = link β i (advance d i) x y * ratio β x y := by
  have hn := s.distinct b.size hk
  apply ratio_horizontal (by have := b.size; omega) s.dir
  · exact b.hit_column s hn w rfl
  · exact b.hit_outside s hn w (Or.inl rfl)
  · exact b.hit_column s hn w (by simp)
  · exact b.hit_column s hn w (by simp)

private theorem right_edge (b : Band β h q k Q R) (s : Span k d i j) (w : Hit i j Q x y) :
    ratio β (flip (advance d j) x) (flip (advance d j) y) =
      link β (advance d j) j x y * ratio β x y := by
  have he : advance d j + (-d, 0) = j := by ext <;> simp [advance]
  have eq := ratio_horizontal (β := β) (i := advance d j) (by have := b.size; omega) s.rev.dir
    (b.hit_beyond s w (Or.inl rfl))
    (b.hit_beyond s w (Or.inr (by simp [advance])))
    (b.hit_beyond s w (Or.inl (by simp)))
    (b.hit_beyond s w (Or.inl (by simp)))
  rw [he] at eq
  exact eq

private theorem both_edges (b : Band β h q k Q R) (s : Span k d i j) (hk : 0 < k)
    (w : Hit i j Q x y) :
    ratio β (flip i (flip (advance d j) x)) (flip i (flip (advance d j) y)) =
      link β i (advance d i) x y * (link β (advance d j) j x y * ratio β x y) := by
  have hn := s.distinct b.size hk
  have it : i ≠ advance d j := s.gap_ne b.size rfl
  have ut : i + (0, 1) ≠ advance d j := s.gap_ne b.size (by simp)
  have lt : i - (0, 1) ≠ advance d j := s.gap_ne b.size (by simp)
  have he := ratio_horizontal (β := β) (i := i) (x := flip (advance d j) x)
    (y := flip (advance d j) y) (by have := b.size; omega) s.dir
    (by rw [flip_other it, flip_other it]; exact b.hit_column s hn w rfl)
    (by rw [flip_other (s.before_ne b.size), flip_other (s.before_ne b.size)]
        exact b.hit_outside s hn w (Or.inl rfl))
    (by rw [flip_other ut, flip_other ut]; exact b.hit_column s hn w (by simp))
    (by rw [flip_other lt, flip_other lt]; exact b.hit_column s hn w (by simp))
  rw [he, ← show advance d i = i + (d, 0) from rfl, link_flip it (s.shift.distinct b.size hk),
    right_edge b s w]

theorem Band.exchange (b : Band β h q k Q R) (s : Span k d i j) (hk : 0 < k)
    (w : Hit i j Q x y) :
    ratio β x y * (link β i (advance d i) x y * (link β (advance d j) j x y - 1) *
      (Q (flip i x) (flip i y) - Q x y)) =
    (1 - link β i (advance d i) x y) *
      (q * (R (flip (advance d j) x) (flip (advance d j) y) - R x y)) := by
  refine four_entries ((b.width (s.gap b.size)).mixed x y)
    ((b.other (s.gap b.size)).mixed x y) (b.step x y) ?_ ?_ ?_
  · rw [← left_edge b s hk w, b.step]
  · rw [← right_edge b s w, b.step]
  rw [← both_edges b s hk w, b.step]

theorem Band.cross_ne (b : Band β h q k Q R) (w : Hit i j Q x y) :
    link β i (advance d i) x y * (link β (advance d j) j x y - 1) *
      (Q (flip i x) (flip i y) - Q x y) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (link_ne _ _ _ _ _)
    (sub_ne_zero.mpr (mt (link_eq_one_iff b.coupling _ _ _ _).mp w.1))) (sub_ne_zero.mpr w.2)

/-- Moving across the interval interchanges the two kinds of endpoint. -/
theorem Band.cross (b : Band β h q k Q R) (s : Span k d i j) (hk : 0 < k)
    (w : Hit i j Q x y) : Hit (advance d j) (advance d i) R x y := by
  have he := mul_ne_zero (ratio_ne β x y) (b.cross_ne (d := d) w)
  rw [b.exchange s hk w] at he
  refine ⟨?_, sub_ne_zero.mp (right_ne_zero_of_mul (right_ne_zero_of_mul he))⟩
  exact mt (link_eq_one_iff b.coupling _ _ _ _).mpr (sub_ne_zero.mp (left_ne_zero_of_mul he)).symm

end StressTensor.IsingIII.Conservation
