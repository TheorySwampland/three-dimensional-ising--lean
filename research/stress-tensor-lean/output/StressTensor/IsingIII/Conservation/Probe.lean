module

public import StressTensor.IsingIII.Conservation.Endpoint

/-! # Resolving a widest pair by two single-site commutators

A diagonal spin at one endpoint and a tilted spin at the other isolate
the finite difference needed in the transfer argument. The opposite
orientation is obtained by conjugating the same double commutator.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {i j t : ι} {A C : Op ι} {h : ℝ} {x y : Cfg ι}

def probe (h : ℝ) (i j : ι) (A : Op ι) : Op ι :=
  br (tilt h i) (br (Z j) A)

theorem rotate_probe (hne : i ≠ j) (he : rotate (-h) A = C) :
    rotate (-h) (probe h i j A) = probe (-h) j i C := by
  rw [probe, probe, rotate_br, rotate_neg_tilt, rotate_br, he]
  exact br_swap (quiet_tilt hne (-h)).brZ C

theorem probe_of_apart (hne : i ≠ j) (ha : Apart i j A) (h : ℝ) : probe h i j A = 0 :=
  (ha.symm hne).1.brTilt h

/-- With simultaneous flips excluded in both pictures the two oriented
probes together detect all remaining dependence of this pair. -/
theorem apart_of_probes (hh : h ≠ 0) (hne : i ≠ j) (he : rotate (-h) A = C)
    (ha : NoDouble i j A) (hc : NoDouble i j C)
    (hij : probe h i j A = 0) (hji : probe h j i A = 0) : Apart i j A := by
  apply Apart.symm _ hne.symm
  apply apart_of_tilt hh hne.symm
  · exact (quiet_iff_tilt hh).mpr ⟨br_Z_eq_zero.mpr ha.diag, hij⟩
  apply quiet_of_two_diag hh
  · apply br_Z_eq_zero.mp
    rw [br_swap (quiet_tilt hne h).brZ]
    exact hji
  rw [rotate_br, rotate_neg_tilt, he]
  exact hc.diag

/-- The probe cannot read a third site separated from its first endpoint. -/
theorem quiet_probe (hne : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (ha : Apart i t A) (h : ℝ) : Quiet t (probe h i j A) := by
  rw [probe, ← br_swap (quiet_tilt hne.symm h).brZ]
  exact (quiet_Z hjt.symm).bracket (ha.tilt_left hit h)

private def factor (h : ℝ) (i j : ι) (x y : Cfg ι) : ℂ :=
  -(Real.sinh (2*h) : ℂ) * ((spin (x i) : ℂ) * ((spin (x j) : ℂ) - spin (y j)))

omit [DecidableEq ι] [Fintype ι] in
private theorem factor_ne (hh : h ≠ 0) (i : ι) (hj : x j ≠ y j) : factor h i j x y ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (sinh_two_ne hh))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (spin_ne_zero _)) (spin_sub_ne hj))

private theorem probe_entry (hne : i ≠ j) (ha : NoDouble i j A) (h : ℝ) (x y : Cfg ι) :
    probe h i j A x (flip i y) = factor h i j x y * (A (flip i x) (flip i y) - A x y) := by
  rw [probe, br_tilt_of_diag h ha.diag, Matrix.smul_apply, smul_eq_mul,
    show Z i = Matrix.diagonal (fun z => (spin (z i) : ℂ)) from rfl, Matrix.diagonal_mul,
    br_X, flip_flip, br_Z, br_Z, flip_other hne.symm, flip_other hne.symm, ← mul_sub]
  simp only [factor, mul_assoc]

theorem probe_ne_iff (hh : h ≠ 0) (hne : i ≠ j) (ha : NoDouble i j A) (x y : Cfg ι) :
    probe h i j A x (flip i y) ≠ 0 ↔ Hit i j A x y := by
  rw [probe_entry hne ha]
  constructor
  · intro e
    refine ⟨?_, sub_ne_zero.mp (right_ne_zero_of_mul e)⟩
    intro hj
    apply e
    simp [factor, hj]
  rintro ⟨hj, hw⟩
  exact mul_ne_zero (factor_ne hh i hj) (sub_ne_zero.mpr hw)

theorem probe_ne_some (hh : h ≠ 0) (hne : i ≠ j) (ha : NoDouble i j A)
    (hp : probe h i j A ≠ 0) : ∃ x y, Hit i j A x y := by
  by_contra! hn
  apply hp
  ext x y
  simpa only [flip_flip, Matrix.zero_apply, not_not] using
    mt (probe_ne_iff hh hne ha x (flip i y)).mp (hn x (flip i y))

theorem diag_probe (hh : h ≠ 0) (hne : i ≠ j) (ha : NoDouble i j A)
    (hti : t ≠ i) (hd : ∀ x y, Hit i j A x y → x t = y t) : DiagAt t (probe h i j A) := by
  intro x y ht
  by_contra hp
  have hw : Hit i j A x (flip i y) :=
    (probe_ne_iff hh hne ha _ _).mp (by rw [flip_flip]; exact hp)
  exact ht (by simpa [hti] using hd _ _ hw)

theorem Hit.eq_of_quiet (w : Hit i j A x y) (hh : h ≠ 0) (hne : i ≠ j)
    (ha : NoDouble i j A) (hti : t ≠ i) (ht : Quiet t (probe h i j A)) : x t = y t := by
  by_contra hxy
  apply (probe_ne_iff hh hne ha x y).mpr w
  exact ht.1 _ _ (by simpa [hti] using hxy)

theorem Hit.diff_of_quiet (w : Hit i j A x y) (hh : h ≠ 0) (hne : i ≠ j)
    (ha : NoDouble i j A) (hit : i ≠ t) (hjt : j ≠ t) (ht : Quiet t (probe h i j A)) :
    A (flip i (flip t x)) (flip i (flip t y)) - A (flip t x) (flip t y) =
      A (flip i x) (flip i y) - A x y := by
  have e := ht.2 x (flip i y)
  rw [flip_comm t i y, probe_entry hne ha, probe_entry hne ha] at e
  have hf : factor h i j (flip t x) (flip t y) = factor h i j x y := by
    simp [factor, hit, hjt]
  rw [hf] at e
  exact mul_left_cancel₀ (factor_ne hh i w.1) e

end StressTensor.IsingIII.Conservation
