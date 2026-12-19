module

public import StressTensor.IsingIII.Conservation.Exchange

/-! # The upper boundary of a family of oriented probes

Fix the two endpoint rows, but allow the columns to range over the
entire torus. For a nonzero incoming difference the outgoing difference
is nonzero as well. At a site ignored by both probes their exchange law
therefore forces invariance of the diagonal multiplier. One row above
the family, this excludes all flips in the row immediately below.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

variable {N k r : ℕ} [NeZero N] {i j t : Site N} {d u v z : ZMod N}
  {Q R : Op (Site N)} {β h : ℝ} {q : ℂ} {x y : Cfg (Site N)}

theorem Band.invariant (b : Band β h q k Q R) (s : Span k d i j) (hk : 0 < k)
    (w : Hit i j Q x y) (hi : i.2 ≠ t.2) (hj : j.2 ≠ t.2)
    (hQ : Quiet t (probe h i j Q))
    (hR : Quiet t (probe (-h) (advance d j) (advance d i) R)) :
    ratio β (flip t x) (flip t y) = ratio β x y := by
  have hit : i ≠ t := fun e => hi (congrArg Prod.snd e)
  have hjt : j ≠ t := fun e => hj (congrArg Prod.snd e)
  have hpt : advance d i ≠ t := fun e => hi (by simpa using congrArg Prod.snd e)
  have hrt : advance d j ≠ t := fun e => hj (by simpa using congrArg Prod.snd e)
  have eqQ := w.diff_of_quiet b.field (s.distinct b.size hk) (b.noDouble s) hit hjt hQ
  have eqR := (b.cross s hk w).diff_of_quiet b.reverse.field
    (s.shift.rev.distinct b.size hk) (b.reverse.noDouble s.shift.rev) hrt hpt hR
  have wf : Hit i j Q (flip t x) (flip t y) := by
    refine ⟨by simpa [hjt] using w.1, sub_ne_zero.mp ?_⟩
    rw [eqQ]
    exact sub_ne_zero.mpr w.2
  have hf := b.exchange s hk wf
  rw [link_flip hit hpt, link_flip hrt hjt, eqQ, eqR, ← b.exchange s hk w] at hf
  exact mul_right_cancel₀ (b.cross_ne (d := d) w) hf

/-- A row outside the two endpoint rows and outside every probe with
these row labels and this orientation. -/
structure FreeRow (h : ℝ) (k : ℕ) (d u v : ZMod N) (Q : Op (Site N)) (z : ZMod N) : Prop where
  left : u ≠ z
  right : v ≠ z
  quiet : ∀ ⦃i j t⦄, Span k d i j → i.2 = u → j.2 = v → t.2 = z →
    Quiet t (probe h i j Q)

theorem FreeRow.reverse (f : FreeRow h k d u v Q z) (b : Band β h q k Q R) (hk : 0 < k) :
    FreeRow (-h) k (-d) v u R z := by
  refine ⟨f.right, f.left, ?_⟩
  intro i j t s hi hj ht
  have sr : Span k d j i := by simpa only [neg_neg] using s.rev
  rw [← rotate_probe (sr.distinct b.size hk) b.change, quiet_rotate_iff b.reverse.field]
  exact f.quiet sr hj hi ht

theorem FreeRow.of_far (hn : 4 * (k + 3) < N) (hk : 0 < k)
    (hr : BoundedBy Prod.snd r Q) (huv : Near r u v) (hz : ¬ Near r u z) (h : ℝ) (d : ZMod N) :
    FreeRow h k d u v Q z := by
  have hu : u ≠ z := by rintro rfl; exact hz (Near.refl _ _)
  have hv : v ≠ z := by rintro rfl; exact hz huv
  refine ⟨hu, hv, ?_⟩
  intro i j t s hi hj ht
  apply quiet_probe (s.distinct hn hk)
  · rintro rfl
    exact hu (hi.symm.trans ht)
  · rintro rfl
    exact hv (hj.symm.trans ht)
  exact hr (by rw [hi, ht]; exact hz)

theorem FreeRow.eq_spin (f : FreeRow h k d u v Q z) (b : Band β h q k Q R)
    (hk : 0 < k) (s : Span k d i j) (hi : i.2 = u) (hj : j.2 = v)
    (w : Hit i j Q x y) (ht : t.2 = z) : x t = y t := by
  refine w.eq_of_quiet b.field (s.distinct b.size hk) (b.noDouble s) ?_
    (f.quiet s hi hj ht)
  rintro rfl
  exact f.left (hi.symm.trans ht)

/-- The bond going down from the free row sees no other varying
neighbour. Its multiplier can be invariant only if this spin agrees. -/
theorem Band.top_eq (b : Band β h q k Q R) (hk : 0 < k)
    (f : FreeRow h k d u v Q (z + 1)) (g : FreeRow h k d u v Q (z + 1 + 1))
    (s : Span k d i j) (hi : i.2 = u) (hj : j.2 = v) (w : Hit i j Q x y)
    (ht : t.2 = z) : x t = y t := by
  let a := t + (0, 1)
  have ha : a.2 = z + 1 := by simp [a, ht]
  have he := b.invariant s hk w (t := a) (by rw [hi, ha]; exact f.left)
    (by rw [hj, ha]; exact f.right) (f.quiet s hi hj ha)
    ((f.reverse b hk).quiet s.shift.rev (by simpa using hj) (by simpa using hi) ha)
  have e := ratio_vertical (β := β) (i := a) (by have := b.size; omega)
    (f.eq_spin b hk s hi hj w ha)
    (f.eq_spin b hk s hi hj w (by simp [ha]))
    (f.eq_spin b hk s hi hj w (by simp [ha]))
    (g.eq_spin b hk s hi hj w (by simp [ha]))
  rw [e] at he
  have hl := mul_right_cancel₀ (ratio_ne β x y) (he.trans (one_mul _).symm)
  simpa only [a, add_sub_cancel_right] using (link_eq_one_iff b.coupling _ _ _ _).mp hl

theorem Band.top_diag (b : Band β h q k Q R) (hk : 0 < k)
    (f : FreeRow h k d u v Q (z + 1)) (g : FreeRow h k d u v Q (z + 1 + 1))
    (hu : u ≠ z) (s : Span k d i j) (hi : i.2 = u) (hj : j.2 = v)
    (ht : t.2 = z) : DiagAt t (probe h i j Q) := by
  refine diag_probe b.field (s.distinct b.size hk) (b.noDouble s) ?_
    (fun _ _ w => b.top_eq hk f g s hi hj w ht)
  rintro rfl
  exact hu (hi.symm.trans ht)

/-- If two successive rows above a given row are free, that row is
free as well, provided some probe with these labels is nonzero. -/
theorem Band.descend (b : Band β h q k Q R) (hk : 0 < k) (s : Span k d i j)
    (w : Hit i j Q x y) (f : FreeRow h k d i.2 j.2 Q (z + 1))
    (g : FreeRow h k d i.2 j.2 Q (z + 1 + 1)) : FreeRow h k d i.2 j.2 Q z := by
  have hi : i.2 ≠ z := fun he =>
    (b.cross s hk w).1 (b.top_eq hk f g s rfl rfl w (by simpa using he))
  have hj : j.2 ≠ z := fun he => w.1 (b.top_eq hk f g s rfl rfl w he)
  refine ⟨hi, hj, ?_⟩
  intro a c t sc ha hc ht
  apply quiet_of_two_diag b.field (b.top_diag hk f g hi sc ha hc ht)
  rw [rotate_probe (sc.distinct b.size hk) b.change]
  exact b.reverse.top_diag hk (f.reverse b hk) (g.reverse b hk) hj sc.rev hc ha ht

theorem Band.probe_zero (b : Band β h q k Q R) (hk : 0 < k)
    (hN : 4 * (r + 3) < N) (hr : BoundedBy Prod.snd r Q) (s : Span k d i j) :
    probe h i j Q = 0 := by
  by_contra hp
  have hn := s.distinct b.size hk
  obtain ⟨x, y, w⟩ := probe_ne_some b.field hn (b.noDouble s) hp
  have hij : Near r i.2 j.2 := by
    by_contra e
    exact hp (probe_of_apart hn (hr e) h)
  let S : Set (ZMod N) := {z | ¬ FreeRow h k d i.2 j.2 Q z}
  have he : S.Nonempty := ⟨i.2, fun f => f.left rfl⟩
  have bound : ∀ z ∈ S, Near r i.2 z := by
    intro z hz
    by_contra he'
    exact hz (FreeRow.of_far b.size hk hr hij he' h d)
  obtain ⟨z, hz, hf, hg⟩ := highest_row hN he bound
  exact hz (b.descend hk s w (not_not.mp hf) (not_not.mp hg))

end StressTensor.IsingIII.Conservation
