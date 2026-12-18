module

public import StressTensor.Route.Comparison
public import StressTensor.Route.Geometry.Main
public import StressTensor.Route.Geometry.Axis

/-! The last step from the positive chamber to the axis only moves
the even color. The double-odd color never needs to live on a mirror. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D

variable {β : ℝ} {R : ℕ} {N M : ℤ} {h k : ℕ} {W : BoxConfig R → ℝ}

def axial (R : ℕ) (N : ℤ) (h : ℕ) (σ : BoxConfig R) : ℝ := -J h (axis N) (extend R σ)

def axialAvg (β : ℝ) (N : ℤ) (W : BoxConfig R → ℝ) (h : ℕ) : ℝ :=
  avg β (fun σ => axial R N h σ * W σ)

theorem axial_pos (hN : N.natAbs ≤ R) (hh : h ≤ R) (hp : 0 < h) :
    axialAvg β N W h = 8 * avg β (fun σ => AD diagonal R (node N h) σ * W σ) := by
  unfold axialAvg
  rw [← avg_mul]
  apply avg_congr
  intro σ
  rw [axial, neg_J_pos hN hh hp, mul_assoc]
  rfl

theorem axial_zero (hN : N.natAbs ≤ R) (hr : 1 ≤ R) :
    axialAvg β N W 0 = 2 * avg β (fun σ =>
      Y diagonal R (axis N) 0 σ * Y diagonal R (node N 1) 3 σ * W σ) := by
  unfold axialAvg
  rw [← avg_mul]
  apply avg_congr
  intro σ
  rw [axial, neg_J_zero hN hr, mul_assoc]

def Away (N : ℤ) (W : BoxConfig R → ℝ) : Prop :=
  ∀ i : ℕ, Positive diagonal R (node N i) 0 W

theorem axial_away (hne : M ≠ N) (hM : M.natAbs ≤ R) (hk : k ≤ R) (hr : 1 ≤ R) :
    Away N (axial R M k) := by
  intro i
  by_cases hp : k = 0
  · subst k
    have h0 : axis M ≠ node N i := by simpa only [node_zero] using node_ne_of_ne hne 0 i
    have h := (Positive.external (axis_valid hM) h0 0).mul
      (Positive.external (node_valid hM hr) (node_ne_of_ne hne 1 i) 3)
    rw [show axial R M 0 = (fun σ => 2 * (Y diagonal R (axis M) 0 σ * Y diagonal R (node M 1) 3 σ)) from funext (neg_J_zero hM hr)]
    exact h.smul (by norm_num : (0 : ℝ) ≤ 2)
  have h := Positive.AD (node_valid hM hk) (node_ne_of_ne hne k i)
  rw [show axial R M k = (fun σ => 8 * AD diagonal R (node M k) σ) from funext (neg_J_pos hM hk (Nat.pos_of_ne_zero hp))]
  exact h.smul (by norm_num : (0 : ℝ) ≤ 8)

namespace Rule

variable (r : Rule β)

def diagonalRate : ℝ := r.rate / 4

theorem diagonalRate_pos : 0 < r.diagonalRate := div_pos r.rate_pos (by norm_num)

theorem diagonalRate_le : r.diagonalRate ≤ r.rate :=
  div_le_self r.rate_pos.le (by norm_num)

theorem diagonalRate_lt : r.diagonalRate < 1 :=
  r.diagonalRate_le.trans_lt r.rate_lt_one

theorem center_edge (hN : N.natAbs ≤ R) (hr : 1 ≤ R) (hw : Away N W) :
    Comparison r.rate
      (avg β (fun σ => AD diagonal R (node N 1) σ * W σ))
      (avg β (fun σ => Y diagonal R (axis N) 0 σ * Y diagonal R (node N 1) 3 σ * W σ)) := by
  have ho := axis_valid hN
  have hz := node_valid hN hr
  have he : ∃ i : Fin 3, node N 1 = axis N + Pi.single i 1 ∨ axis N = node N 1 + Pi.single i 1 :=
    ⟨0, Or.inl (by simp [node])⟩
  have hp := ((Good.AD hz).mul (hw 1).good)
  have hr' : Positive diagonal R (node N 1) 2 (fun σ =>
        Y diagonal R (axis N) 0 σ * Y diagonal R (node N 1) 3 σ * W σ) := by
    apply Positive.mono (((Positive.atom ho 0 (n := 1) (by split <;> decide)).mul
      (Positive.atom hz 3 (n := 1) (by split <;> decide))).mul (hw 1))
    decide
  have E := diagonalEdges R
  refine ⟨r.rate_pos.le, r.poly.nonneg E hp, r.poly.nonneg E hr'.good, ?_, ?_⟩
  · have hl := r.poly.edge E ho hz he 0 hr'.good
    refine (mul_le_mul_of_nonneg_right r.rate_le_d (r.poly.nonneg E hp)).trans ?_
    apply (le_of_eq _).trans hl
    congr 1
    apply avg_congr
    intro σ
    unfold AD
    linear_combination -(Y diagonal R (node N 1) 0 σ * Y diagonal R (node N 1) 3 σ * W σ) *
      (Y_axis_sq hN σ)
  · have hl := r.poly.edge E ho hz he 0 hp
    have hpay := r.poly.pay E hz (node_open N one_pos) hr' (floor_single hz 0)
    unfold rate
    rw [div_mul_eq_mul_div, div_le_iff₀ (cost_pos _)]
    apply (mul_le_mul_of_nonneg_left hpay (sq_nonneg r.d)).trans
    rw [mul_left_comm, mul_comm _ (Cost _)]
    apply mul_le_mul_of_nonneg_left _ (cost_pos _).le
    refine (mul_le_mul_of_nonneg_right
      (show r.d ^ 2 ≤ r.d by rw [sq]; exact mul_le_of_le_one_right r.pos.le r.lt.le)
      (r.poly.nonneg E (hr'.good.mul ((Good.atom hz 0).pow 2)))).trans ?_
    apply (le_of_eq _).trans hl
    congr 1
    apply avg_congr
    intro σ
    unfold AD
    ring

theorem first (hN : N.natAbs ≤ R) (hr : 1 ≤ R) (hw : Away N W) :
    Comparison r.diagonalRate (axialAvg β N W 1) (axialAvg β N W 0) := by
  rw [axial_pos hN hr one_pos, axial_zero hN hr]
  have h := r.center_edge hN hr hw
  refine ⟨r.diagonalRate_pos.le, mul_nonneg (by norm_num) h.left,
    mul_nonneg (by norm_num) h.right, ?_, ?_⟩
  · unfold diagonalRate
    linarith only [h.lower]
  unfold diagonalRate
  linarith only [h.reverse, h.left]

theorem step (hN : N.natAbs ≤ R) (hh : h+1 ≤ R) (hp : 0 < h) (hw : Away N W) :
    Comparison r.diagonalRate (axialAvg β N W (h+1)) (axialAvg β N W h) := by
  rw [axial_pos hN hh (Nat.succ_pos _), axial_pos hN (Nat.le_of_succ_le hh) hp]
  have hne : node N h ≠ node N (h+1) :=
    (node_injective N).ne (Nat.ne_of_lt (Nat.lt_succ_self _))
  exact (((r.compare_edge (diagonalEdges R) (node_valid hN (Nat.le_of_succ_le hh))
    (node_valid hN hh) (node_open N hp) (node_open N (Nat.succ_pos _)) hne
    ⟨0, Or.inl (node_succ N h)⟩ (hw h) (hw _)).symm).scale
    (by norm_num : (0 : ℝ) ≤ 8)).weaken r.diagonalRate_pos.le r.diagonalRate_le

/-- The same constant works for the nearest-neighbor and unit axial-pair readings. -/
theorem diagonal_chain (hN : N.natAbs ≤ R) (hh : h ≤ R) (hp : 0 < h)
    (hk : k ≤ 1) (hw : Away N W) :
    Comparison (r.diagonalRate ^ h) (axialAvg β N W h) (axialAvg β N W k) := by
  induction h, hp using Nat.le_induction with
  | base =>
    rw [pow_one]
    have h := r.first hN hh hw
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact h
    exact (Comparison.refl h.left).weaken r.diagonalRate_pos.le r.diagonalRate_lt.le
  | succ h hp ih =>
    rw [pow_succ']
    exact (r.step hN hh hp hw).trans (ih (Nat.le_of_succ_le hh))

end Rule
end StressTensor.Route
end
