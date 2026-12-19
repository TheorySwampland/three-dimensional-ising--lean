module

public import StressTensor.IsingIII.Conservation.Contact.Pairing

/-! # Separation by exterior layer tests

Pinning just the two layers adjacent to an unobserved interval extracts
one matrix entry multiplied by a strictly positive transition weight.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N : ℕ} [NeZero N] {β : ℝ}

private theorem positive_power (L : Slice N β) (m : ℕ) (x y : Cfg (Site N)) :
    ∃ r : ℝ, 0 < r ∧ (L.T.val ^ (m + 1)) x y = (r : ℂ) := by
  induction m generalizing x with
  | zero =>
    rw [pow_one, L.entry]
    exact ⟨_, Real.exp_pos _, rfl⟩
  | succ m ih =>
    choose w hw he using ih
    let u := fun z : Cfg (Site N) =>
      Real.exp (β * (energy x + ∑ i, spin (x i) * spin (z i)))
    refine ⟨∑ z, u z * w z, Finset.sum_pos (fun z _ => mul_pos (Real.exp_pos _) (hw z))
      Finset.univ_nonempty, ?_⟩
    rw [pow_succ', Matrix.mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [L.entry, he, Complex.ofReal_mul]

private def pin (x : Cfg (Site N)) : Layer N := fun y => if y = x then 1 else 0

private theorem trace_pins (M B : Op (Site N)) (x y : Cfg (Site N)) :
    Matrix.trace (M * layerDiag (pin y) * B * layerDiag (pin x)) = M x y * B y x := by
  have ht (A : Op (Site N)) :
      Matrix.trace (A * layerDiag (pin x)) = A x x := by
    simp [Matrix.trace, layerDiag, pin, Matrix.mul_diagonal, apply_ite]
  rw [ht, Matrix.mul_apply]
  simp [layerDiag, pin, Matrix.mul_diagonal, apply_ite, ite_mul]

private theorem free_chain (L : Slice N β) (g : Test N) (t : ZMod N) (k : ℕ)
    (h : ∀ j : ℕ, j < k → g (t + j) = fun _ => 1) :
    chain (L.factor g) t k = L.T.val ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have ht : g t = fun _ => 1 := by simpa using h 0 (by omega)
    rw [chain_succ, ih, Slice.factor, ht, layerDiag_one, one_mul, pow_succ']
    intro j hj
    rw [add_right_comm, add_assoc, ← Nat.cast_succ]
    exact h _ (by omega)

private theorem pin_formula (L : Slice N β) (g : Test N) (t : ZMod N)
    (k m : ℕ) (x y : Cfg (Site N)) (A : Op (Site N))
    (hn : k + (m + 1 + 1) = N)
    (h₁ : ∀ j : ℕ, j < k → g (t + j) = fun _ => 1)
    (hy : g (t + k) = pin y)
    (h₂ : ∀ j : ℕ, j < m → g (t + k + 1 + j) = fun _ => 1)
    (hx : g (t + k + 1 + m) = pin x) :
    L.pair t g A = (L.T.val * A * L.T.val ^ k) x y * (L.T.val ^ (m + 1)) y x := by
  have hc : chain (L.factor g) t (k + (m + 1 + 1)) =
      L.T.val ^ k * (layerDiag (pin y) * L.T.val *
        (L.T.val ^ m * (layerDiag (pin x) * L.T.val))) := by
    rw [chain_add, chain_succ, chain_add _ _ m 1, chain_succ, chain_zero, mul_one,
      free_chain L g _ k h₁, free_chain L g _ m h₂, Slice.factor, Slice.factor, hy, hx]
  rw [hn] at hc
  rw [Slice.pair, hc]
  simp only [← mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [← mul_assoc]
  rw [mul_assoc (_ * layerDiag (pin y)) L.T.val (L.T.val ^ m),
    ← pow_succ', trace_pins]

/-- Scalar products with tests fixed to one along the first `k` layers
determine the inserted matrix as soon as two exterior layers remain. -/
theorem Slice.pair_separates {N k : ℕ} [NeZero N] {β : ℝ}
    (L : Slice N β) (t : ZMod N) (hk : k + 2 ≤ N) {A : Op (Site N)}
    (h : ∀ g : Test N, (∀ j : ℕ, j < k → g (t + j) = fun _ => 1) →
      L.pair t g A = 0) : A = 0 := by
  apply (L.T.isUnit.pow k).mul_right_cancel
  apply L.T.isUnit.mul_left_cancel
  rw [← mul_assoc, zero_mul, mul_zero]
  ext x y
  let m := N - (k + 2)
  have hn : k + (m + 1 + 1) = N := by omega
  let g : Test N := fun s =>
    if (s - t).val = k then pin y
    else if (s - t).val = k + 1 + m then pin x
    else fun _ => 1
  have hv (j : ℕ) (hj : j < N) : g (t + j) =
      if j = k then pin y else if j = k + 1 + m then pin x else fun _ => 1 := by
    simp only [g, add_sub_cancel_left, ZMod.val_natCast_of_lt hj]
  have h₁ (j : ℕ) (hj : j < k) : g (t + j) = fun _ => 1 := by
    rw [hv _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hy : g (t + k) = pin y := by rw [hv _ (by omega), ite_eq_left rfl]
  have hs (j : ℕ) : t + k + 1 + j = t + ((k + 1 + j : ℕ) : ZMod N) := by
    simp only [Nat.cast_add, Nat.cast_one, add_assoc]
  have h₂ (j : ℕ) (hj : j < m) : g (t + k + 1 + j) = fun _ => 1 := by
    rw [hs, hv _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hx : g (t + k + 1 + m) = pin x := by
    rw [hs, hv _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hz := h g h₁
  rw [pin_formula L g t k m x y A hn h₁ hy h₂ hx] at hz
  obtain ⟨r, hr, he⟩ := positive_power L m y x
  rw [he] at hz
  exact (mul_eq_zero_iff_right (Complex.ofReal_ne_zero.mpr hr.ne')).mp hz

end StressTensor.IsingIII.Conservation.Lattice
