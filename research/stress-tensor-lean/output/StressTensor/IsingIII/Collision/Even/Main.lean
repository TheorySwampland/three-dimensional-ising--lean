module

public import StressTensor.IsingIII.Collision.Even.Pair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A fixed separated pair and a single null vector rule out all
even-order higher-charge identities of the magnetic kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.EvenOrder

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff Topology

variable {m : ℕ} {K : CorrelationKernel} {Δ c : ℝ}

/-- The first coordinate vector specifies the relative displacement. -/
def axis : Point 2 := ![1, 0, 0]

/-- A null vector with nonzero projection onto the displacement. -/
def direction : Fin 3 → ℂ := ![1, Complex.I, 0]

theorem axis_ne : axis ≠ 0 := fun he => by
  have h : (1 : ℝ) = 0 := congrFun he 0
  exact one_ne_zero h

theorem axis_radius : radius axis = 1 := by
  simp [radius, axis, Fin.sum_univ_three]

theorem direction_null : (∑ i, direction i * direction i) = 0 := by
  simp [direction, Fin.sum_univ_three]

theorem phase_axis : phase direction axis = 1 := by
  simp [phase, axis, direction, Fin.sum_univ_three]

theorem pair_injective : Function.Injective ![axis, (0 : Point 2)] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (axis_ne hij).elim
  · exact (axis_ne hij.symm).elim
  · rfl

/-- A closed formula at unit separation. -/
theorem pair_value (hm : Even m)
    (h : ∀ x y : Point 2, x ≠ y → K 2 ![x,y] = c * radius (x - y) ^ (-2 * Δ)) :
    (∑ j, D_m m K ![axis, 0] j direction) =
      2 * (c : ℂ) * ↑(∏ i ∈ Finset.range m, (-2 * Δ - 2 * (i : ℝ))) := by
  rw [pair_sum axis_ne h, sub_zero, jet_power axis_ne direction_null, phase_axis, axis_radius,
    Real.one_rpow, hm.neg_one_pow, Complex.ofReal_one, one_pow, mul_one, mul_one, one_add_one_eq_two]

theorem witness (hm : Even m) (hΔ : 0 < Δ) (hc : 0 < c)
    (h : ∀ x y : Point 2, x ≠ y → K 2 ![x,y] = c * radius (x - y) ^ (-2 * Δ)) :
    (∑ j, D_m m K ![axis, 0] j direction) ≠ 0 := by
  rw [pair_value hm h]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'))
    (Complex.ofReal_ne_zero.mpr (coefficient_ne_zero m (by linarith) (by linarith)))

/-- Every even-order identity already fails on this separated magnetic pair. -/
theorem not_vanishes (hm : Even m) (hΔ : 0 < Δ) (hc : 0 < c)
    (h : ∀ x y : Point 2, x ≠ y → K 2 ![x,y] = c * radius (x - y) ^ (-2 * Δ)) :
    ¬ Vanishes m K :=
  fun hv => witness hm hΔ hc h (hv 2 _ pair_injective direction direction_null)

end StressTensor.IsingIII.Collision.EvenOrder
end
