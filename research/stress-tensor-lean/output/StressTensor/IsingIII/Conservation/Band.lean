module

public import StressTensor.IsingIII.Conservation.Pair
public import StressTensor.IsingIII.Conservation.Geometry
import Mathlib.Tactic.Ring

/-! # Column bounds and the two transfer pictures

We work with a pair of matrices related by the field conjugation. Their
entrywise equation involves a nonzero multiplier. Exchanging the matrices
negates both couplings and inverts the eigenvalue.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

variable {N r k : ℕ} [NeZero N] {i j t : Site N} {Q R : Op (Site N)}
  {β h : ℝ} {q : ℂ} {d : ZMod N}

def BoundedBy (f : Site N → ZMod N) (k : ℕ) (Q : Op (Site N)) : Prop :=
  ∀ ⦃i j⦄, ¬ Near k (f i) (f j) → Apart i j Q

theorem BoundedBy.rotate {f : Site N → ZMod N} (ha : BoundedBy f k Q) (hh : h ≠ 0) :
    BoundedBy f k (rotate h Q) := by
  intro i j hn
  exact (ha hn).rotate (by rintro rfl; exact hn (Near.refl _ _)) hh

theorem LocalSum.bound (ha : LocalSum r Q) (f : Site N → ZMod N)
    (hf : ∀ (a i : Site N), i ∈ box a r → f i ∈ arc (f a) r) :
    BoundedBy f r Q := by
  obtain ⟨m, a, A, hs, rfl⟩ := ha
  intro i j hn
  apply Apart.sum
  intro b _
  by_cases hi : i ∈ box (a b) r
  · have hj : j ∉ box (a b) r := fun e => hn (near_of_arc (hf _ _ hi) (hf _ _ e))
    exact (Apart.of_left ((hs b).quiet hj) i).symm (fun e => hj (e ▸ hi))
  exact Apart.of_left ((hs b).quiet hi) j

theorem LocalSum.column (ha : LocalSum r Q) : BoundedBy Prod.fst r Q :=
  ha.bound _ fun _ _ e => e.1

theorem LocalSum.row (ha : LocalSum r Q) : BoundedBy Prod.snd r Q :=
  ha.bound _ fun _ _ e => e.2

/-- The hypotheses needed while reducing the largest possible column
separation. The row bound will be used only at the last step. -/
structure Band (β h : ℝ) (q : ℂ) (k : ℕ) (Q R : Op (Site N)) : Prop where
  size : 4 * (k + 3) < N
  coupling : β ≠ 0
  field : h ≠ 0
  scale : q ≠ 0
  change : rotate (-h) Q = R
  step : ∀ x y, ratio β x y * Q x y = q * R x y
  width : BoundedBy Prod.fst k Q

theorem Band.other (b : Band β h q k Q R) : BoundedBy Prod.fst k R := by
  rw [← b.change]
  exact b.width.rotate (neg_ne_zero.mpr b.field)

theorem Band.reverse (b : Band β h q k Q R) : Band (-β) (-h) q⁻¹ k R Q := by
  refine ⟨b.size, neg_ne_zero.mpr b.coupling, neg_ne_zero.mpr b.field,
    inv_ne_zero b.scale, ?_, ?_, b.other⟩
  · rw [← b.change, rotate_neg_rotate]
  intro x y
  have hi : ratio (-β) x y * ratio β x y = 1 := by
    rw [ratio, ratio, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one]
  apply mul_left_cancel₀ b.scale
  rw [mul_inv_cancel_left₀ b.scale, mul_left_comm, ← b.step, ← mul_assoc, hi, one_mul]

theorem Band.nonzero (b : Band β h q k Q R) (x y : Cfg (Site N)) :
    Q x y ≠ 0 ↔ R x y ≠ 0 := by
  have he := b.step x y
  have hz := congrArg (fun z : ℂ => z = 0) he
  simpa only [mul_eq_zero, ratio_ne, b.scale, false_or, ne_eq] using
    not_congr (Iff.of_eq hz)

/-- Clear the field inverse on the right before taking entries. -/
theorem band_of_intertwine (hN : 4 * (r + 3) < N) (hb : β ≠ 0) (hh : h ≠ 0)
    (hq : q ≠ 0) (ha : LocalSum r R) (he : U β h * R = q • (R * U β h)) :
    Band β h q r (rotate h R) R := by
  refine ⟨hN, hb, hh, hq, rotate_neg_rotate _ _, ?_, ha.column.rotate hh⟩
  have hm : D β * rotate h R = q • (R * D β) := by
    have e := congrArg (fun A : Op (Site N) => A * B (-h)) he
    simpa only [U, rotate, Matrix.smul_mul, mul_assoc, B_mul_neg, mul_one] using e
  intro x y
  have e := congrArg (fun A : Op (Site N) => A x y) hm
  simp only [D, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul] at e
  rw [ratio, mul_sub, Real.exp_sub, Complex.ofReal_div, div_mul_eq_mul_div,
    div_eq_iff (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)), mul_assoc]
  exact e

/-- Ordered endpoints at the current maximal separation. Either orientation
is allowed. The row coordinates are arbitrary. -/
structure Span (k : ℕ) (d : ZMod N) (i j : Site N) : Prop where
  dir : d = 1 ∨ d = -1
  col : j.1 = i.1 + k * d

omit [NeZero N] in
theorem Span.rev (s : Span k d i j) : Span k (-d) j i := by
  refine ⟨?_, ?_⟩
  · rcases s.dir with he | he <;> simp [he]
  rw [s.col, mul_neg, add_neg_cancel_right]

omit [NeZero N] in
theorem Span.move (s : Span k d i j) (e : ZMod N) :
    Span k d (i + (e, 0)) (j + (e, 0)) := by
  refine ⟨s.dir, ?_⟩
  simp only [Prod.fst_add, s.col, add_right_comm i.1 (↑k * d) e]

omit [NeZero N] in
theorem Span.distinct (s : Span k d i j) (hN : 4 * (k + 3) < N) (hk : 0 < k) : i ≠ j := by
  have hne := not_near_of_step hN hk (by omega) s.dir s.col
  exact fun e => hne (by rw [e]; exact Near.refl _ _)

omit [NeZero N] in
theorem Span.outside (s : Span k d i j) (hN : 4 * (k + 3) < N)
    (ht : t.1 = i.1 - d ∨ t.1 = i.1 - d - d) : ¬ Near k j.1 t.1 := by
  intro hn
  rcases ht with ht | ht
  · apply not_near_of_step (a := t.1) (b := j.1) (m := k + 1) hN (by omega)
      (by omega) s.dir _ hn.symm
    rw [s.col, ht, Nat.cast_add, Nat.cast_one]
    ring
  · apply not_near_of_step (a := t.1) (b := j.1) (m := k + 2) hN (by omega)
      (by omega) s.dir _ hn.symm
    rw [s.col, ht, Nat.cast_add, Nat.cast_ofNat]
    ring

end StressTensor.IsingIII.Conservation
