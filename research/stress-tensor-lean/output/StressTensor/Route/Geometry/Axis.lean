module

public import StressTensor.Route.Geometry.Site
public import StressTensor.Route.Polynomial.Limit

/-! The two diagonal-mirror shear readings at a site on the common axis.
The positive-separation pair is exactly eight times the product of the
even and double-odd colors, with a minus sign. The nearest-neighbor
reading takes its even color from the fixed site. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

def axis (N : ℤ) : Site := Pi.single 2 N

def node (N : ℤ) (h : ℕ) : Site := axis N + Pi.single 0 (h : ℤ)

variable {R h k : ℕ} {N M : ℤ}

@[simp] theorem node_zero (N : ℤ) : node N 0 = axis N := by
  simp [node]

theorem node_succ (N : ℤ) (h : ℕ) :
    node N (h+1) = node N h + Pi.single 0 1 := by
  ext d
  by_cases hd : d = 0 <;> simp [node, hd, add_assoc]

theorem node_ne_of_ne (hne : N ≠ M) (h k : ℕ) : node N h ≠ node M k := by
  intro he
  exact hne (by simpa [node, axis] using congrFun he 2)

theorem node_injective (N : ℤ) : Function.Injective (node N) := by
  intro h k he
  simpa [node, axis] using congrFun he 0

theorem node_valid (hN : N.natAbs ≤ R) (hh : h ≤ R) : Valid diagonal R (node N h) := by
  constructor
  · simp [diagonal, diagonalChamber, node, axis]
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  fin_cases i <;> simp [node, axis] <;> omega

theorem axis_valid (hN : N.natAbs ≤ R) : Valid diagonal R (axis N) := by
  simpa only [node_zero] using node_valid hN (Nat.zero_le R)

theorem node_s (N : ℤ) (h : ℕ) : diagonal.s (node N h) = axis N + Pi.single 1 (h : ℤ) := by
  ext d
  fin_cases d <;> simp [diagonal, diagonalS, node, axis]

theorem node_t (N : ℤ) (h : ℕ) : diagonal.t (node N h) = axis N - Pi.single 1 (h : ℤ) := by
  ext d
  fin_cases d <;> simp [diagonal, diagonalT, node, axis]

theorem node_st (N : ℤ) (h : ℕ) :
    diagonal.s (diagonal.t (node N h)) = axis N - Pi.single 0 (h : ℤ) := by
  ext d
  fin_cases d <;> simp [diagonal, diagonalS, diagonalT, node, axis]

theorem node_open (N : ℤ) {h : ℕ} (hh : 0 < h) :
    node N h ≠ diagonal.s (node N h) ∧ node N h ≠ diagonal.t (node N h) ∧
      node N h ≠ diagonal.s (diagonal.t (node N h)) := by
  rw [node_st, node_s, node_t]
  refine ⟨?_, ?_, ?_⟩ <;> intro he <;> have := congrFun he 0 <;>
    simp [node, axis] at this <;> omega

theorem Y_node (hN : N.natAbs ≤ R) (hh : h ≤ R) (σ : BoxConfig R) (c : Color) :
    Y diagonal R (node N h) c σ =
      let w := spinValue (extend R σ)
      channel (w (axis N + Pi.single 0 (h : ℤ))) (w (axis N + Pi.single 1 (h : ℤ)))
        (w (axis N - Pi.single 1 (h : ℤ))) (w (axis N - Pi.single 0 (h : ℤ))) c := by
  have hm := (node_valid hN hh).2
  simp only [Y]
  rw [← extend_localSpin hm, ← extend_localSpin (diagonal.box_s hm),
    ← extend_localSpin (diagonal.box_t hm),
    ← extend_localSpin (diagonal.box_s (diagonal.box_t hm)), node_st, node_s, node_t]
  rfl

theorem Y_axis (hN : N.natAbs ≤ R) (σ : BoxConfig R) :
    Y diagonal R (axis N) 0 σ = spinValue (extend R σ) (axis N) := by
  rw [← node_zero N, Y_node hN (Nat.zero_le R)]
  simp [channel]
  ring

private theorem spin_sq (ω : SpinConfiguration) (x : Site) : spinValue ω x ^ 2 = 1 := by
  cases e : ω x <;> norm_num [spinValue, e]

theorem Y_axis_sq (hN : N.natAbs ≤ R) (σ : BoxConfig R) :
    Y diagonal R (axis N) 0 σ ^ 2 = 1 := by
  rw [Y_axis hN]
  exact spin_sq _ _

theorem neg_J_pos (hN : N.natAbs ≤ R) (hh : h ≤ R) (hpos : 0 < h) (σ : BoxConfig R) :
    -J h (axis N) (extend R σ) =
      8 * (Y diagonal R (node N h) 0 σ * Y diagonal R (node N h) 3 σ) := by
  rw [J, ite_eq_right hpos.ne', Y_node hN hh, Y_node hN hh]
  simp [channel]
  linear_combination
    (spin_sq (extend R σ) (axis N + Pi.single 0 (h : ℤ)) +
       spin_sq (extend R σ) (axis N - Pi.single 0 (h : ℤ)) -
       spin_sq (extend R σ) (axis N + Pi.single 1 (h : ℤ)) -
       spin_sq (extend R σ) (axis N - Pi.single 1 (h : ℤ))) / 2

theorem neg_J_zero (hN : N.natAbs ≤ R) (hr : 1 ≤ R) (σ : BoxConfig R) :
    -J 0 (axis N) (extend R σ) =
      2 * (Y diagonal R (axis N) 0 σ * Y diagonal R (node N 1) 3 σ) := by
  rw [Y_axis hN, Y_node hN hr]
  simp [J, bondDifference, bond, channel]
  ring

end StressTensor.Route
end
