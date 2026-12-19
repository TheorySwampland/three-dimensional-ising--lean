module

public import StressTensor.IsingIII.Conservation.Band

/-! # Absence of simultaneous endpoint flips

A matrix element flipping both endpoint columns would be unchanged under
a common exterior spin flip. The diagonal multiplier changes under the
same operation, which contradicts the transfer equation. This includes
the case of a single column.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

variable {ι : Type} {A : Op ι} {a b : ι}

def NoDouble (a b : ι) (A : Op ι) : Prop :=
  ∀ ⦃x y⦄, x a ≠ y a → x b ≠ y b → A x y = 0

theorem NoDouble.diag [DecidableEq ι] [Fintype ι] (hn : NoDouble a b A) :
    DiagAt a (br (Z b) A) := by
  intro x y ha
  rw [br_Z]
  by_cases hb : x b = y b
  · rw [hb, sub_self, zero_mul]
  rw [hn ha hb, mul_zero]

/-- A nonzero difference in one common spin, restricted to entries
flipping the site at the opposite end. -/
def Hit [DecidableEq ι] (a b : ι) (A : Op ι) (x y : Cfg ι) : Prop :=
  x b ≠ y b ∧ A (flip a x) (flip a y) ≠ A x y

theorem Hit.eq_of_apart [DecidableEq ι] [Fintype ι] {t : ι} {x y : Cfg ι}
    (w : Hit a b A x y) (hta : t ≠ a) (ht : Apart t a A) : x t = y t :=
  by_contra fun h => w.2 (ht.flip_eq hta h)

theorem Hit.eq_of_noDouble [DecidableEq ι] {t : ι} {x y : Cfg ι}
    (w : Hit a b A x y) (hne : a ≠ b) (ht : NoDouble t b A) : x t = y t := by
  by_contra h
  apply w.2
  rw [ht h w.1]
  apply ht
  · by_cases e : t = a
    · subst t
      simpa using h
    simpa [e] using h
  simpa [hne.symm] using w.1

variable {N k : ℕ} [NeZero N] {i j t : Site N} {Q R : Op (Site N)}
  {β h : ℝ} {q : ℂ} {d : ZMod N} {x y : Cfg (Site N)}

omit [NeZero N] in
theorem not_near_ne {f : Site N → ZMod N} (hn : ¬ Near k (f i) (f j)) : i ≠ j := by
  rintro rfl
  exact hn (Near.refl _ _)

/-- At the greatest allowed separation, a common exterior spin
has only one neighbour at which a flip is possible. -/
theorem Band.noDouble (b : Band β h q k Q R) (s : Span k d i j) : NoDouble i j Q := by
  intro x y hi hj
  by_contra hn
  let t := i - (d, 0)
  have out {u : Site N} (hu : u.1 = i.1 - d ∨ u.1 = i.1 - d - d) : x u = y u := by
    by_contra h
    exact hn ((b.width (s.outside b.size hu)).zero_of_diff hj h)
  have far : ¬ Near k j.1 t.1 := s.outside b.size (Or.inl rfl)
  have hne : j ≠ t := not_near_ne (f := Prod.fst) far
  have eqQ := (b.width far).flip_eq hne hj
  have eqR := (b.other far).flip_eq hne hj
  have hr := ratio_horizontal (β := β) (i := t) (by have := b.size; omega) s.dir
    (out (Or.inl rfl)) (out (Or.inr rfl))
    (out (Or.inl (by simp [t]))) (out (Or.inl (by simp [t])))
  have e := b.step (flip t x) (flip t y)
  rw [eqQ, eqR, hr, ← b.step, mul_assoc] at e
  have he := mul_right_cancel₀ (mul_ne_zero (ratio_ne β x y) hn)
    (e.trans (one_mul _).symm)
  have hi' := (link_eq_one_iff b.coupling _ _ _ _).mp he
  exact hi (by simpa [t] using hi')

theorem Band.single (b : Band β h q 0 Q R) : ∃ c : ℂ, Q = c • (1 : Op (Site N)) := by
  apply scalar_of_quiet
  intro i
  have s : Span 0 1 i i := ⟨Or.inl rfl, by simp⟩
  apply quiet_of_two_diag b.field
  · exact fun _ _ he => b.noDouble s he he
  rw [b.change]
  exact fun _ _ he => b.reverse.noDouble s he he

theorem Band.hit_column (b : Band β h q k Q R) (s : Span k d i j) (hne : i ≠ j)
    (w : Hit i j Q x y) (ht : t.1 = i.1) : x t = y t := by
  apply w.eq_of_noDouble hne
  exact b.noDouble (d := d) ⟨s.dir, by rw [ht, s.col]⟩

theorem Band.hit_outside (b : Band β h q k Q R) (s : Span k d i j) (hne : i ≠ j)
    (w : Hit i j Q x y) (ht : t.1 = i.1 - d ∨ t.1 = i.1 - d - d) : x t = y t := by
  apply w.eq_of_noDouble hne
  have ha := b.width (i := t) (j := j) (fun e => s.outside b.size ht e.symm)
  exact fun _ _ h₁ h₂ => ha.zero_of_diff h₁ h₂

theorem Band.hit_beyond (b : Band β h q k Q R) (s : Span k d i j)
    (w : Hit i j Q x y) (ht : t.1 = j.1 + d ∨ t.1 = j.1 + d + d) : x t = y t := by
  have hn : ¬ Near k i.1 t.1 :=
    s.rev.outside b.size (by simpa only [sub_neg_eq_add] using ht)
  exact w.eq_of_apart (not_near_ne (f := Prod.fst) hn).symm
    (b.width (fun e => hn e.symm))

end StressTensor.IsingIII.Conservation
