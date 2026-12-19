module

public import StressTensor.IsingIII.Conservation.Top

/-! # Rigidity of finite-range charges on a periodic slice

Each summand may be placed and weighted independently. The two-site
test reduces the column width, using the row bound at every step. The
proof uses only matrix elements and finite sums.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

variable {N r k : ℕ} [NeZero N] {β h : ℝ} {q : ℂ} {Q R : Op (Site N)}

theorem Band.narrow (b : Band β h q (k + 1) Q R)
    (hN : 4 * (r + 3) < N) (hr : BoundedBy Prod.snd r Q) : Band β h q k Q R := by
  refine ⟨by have := b.size; omega, b.coupling, b.field, b.scale, b.change, b.step, ?_⟩
  intro i j hn
  by_cases he : Near (k + 1) i.1 j.1
  · obtain ⟨m, hm, hcol⟩ := he
    have hkm : k < m := lt_of_not_ge (fun e => hn ⟨m, e, hcol⟩)
    have hem : m = k + 1 := by omega
    subst m
    obtain ⟨d, s⟩ : ∃ d, Span (k + 1) d i j := by
      rcases hcol with h₁ | h₂
      · exact ⟨1, Or.inl rfl, by simpa only [mul_one] using h₁⟩
      · exact ⟨-1, Or.inr rfl, by rw [mul_neg_one, ← sub_eq_add_neg, h₂, add_sub_cancel_right]⟩
    have hk := Nat.succ_pos k
    exact apart_of_probes b.field (s.distinct b.size hk) b.change (b.noDouble s)
      (b.reverse.noDouble s) (b.probe_zero hk hN hr s) (b.probe_zero hk hN hr s.rev)
  exact b.width he

theorem Band.scalar (b : Band β h q k Q R)
    (hN : 4 * (r + 3) < N) (hr : BoundedBy Prod.snd r Q) :
    ∃ c : ℂ, Q = c • (1 : Op (Site N)) := by
  induction k with
  | zero => exact b.single
  | succ k ih => exact ih (b.narrow hN hr)

theorem Band.conclusion (b : Band β h q k Q R)
    (hN : 4 * (r + 3) < N) (hr : BoundedBy Prod.snd r Q) :
    (∃ c : ℂ, R = c • (1 : Op (Site N))) ∧ (q ≠ 1 → R = 0) := by
  obtain ⟨c, hc⟩ := b.scalar hN hr
  have he : R = c • (1 : Op (Site N)) := by
    rw [← b.change, hc, rotate, Matrix.mul_smul, Matrix.smul_mul, mul_one, B_mul_neg]
  refine ⟨⟨c, he⟩, ?_⟩
  intro hq
  let x : Cfg (Site N) := fun _ => false
  have hcx := b.step x x
  simp only [hc, he, ratio, sub_self, mul_zero, Real.exp_zero, Complex.ofReal_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, one_mul, mul_one] at hcx
  have hz : c = 0 := by
    by_contra hn
    exact hq (mul_right_cancel₀ hn (hcx.symm.trans (one_mul c).symm))
  rw [he, hz, zero_smul]

/-- Every finite sum of rectangular local operators intertwining the
slice transfer up to nonzero scale is scalar, and vanishes at all
scales other than one. No translation symmetry is assumed. -/
theorem rigidity (hN : 4 * (r + 3) < N) (hb : β ≠ 0) (hh : h ≠ 0) (hq : q ≠ 0)
    (ha : LocalSum r Q) (he : U β h * Q = q • (Q * U β h)) :
    (∃ c : ℂ, Q = c • (1 : Op (Site N))) ∧ (q ≠ 1 → Q = 0) :=
  (band_of_intertwine hN hb hh hq ha he).conclusion hN (ha.row.rotate hh)

theorem finite_rigidity : Rigidity := by
  intro N r _ hN β h hb hh q hq Q ha he
  exact rigidity hN hb hh hq ha he

theorem commuting_scalar (hN : 4 * (r + 3) < N) (hb : β ≠ 0) (hh : h ≠ 0)
    (ha : LocalSum r Q) (he : U β h * Q = Q * U β h) :
    ∃ c : ℂ, Q = c • (1 : Op (Site N)) :=
  (rigidity hN hb hh one_ne_zero ha (by rw [one_smul, he])).1

end StressTensor.IsingIII.Conservation
