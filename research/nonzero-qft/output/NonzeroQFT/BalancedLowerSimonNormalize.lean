module

public import NonzeroQFT.BalancedLowerSimonSwitch

/-! Normalization of the finite Simon inequality by the two graph partition sums. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

open scoped BigOperators

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]

private theorem expectation_pair_eq_highTemperatureSum (left right : E → V) (T : Finset E)
    (β : ℝ) (x y : V) :
    expectation T (edgeExponents left right) (fun _ => β) (Pi.single x 1 + Pi.single y 1) =
      highTemperatureSum left right T β (Current.vertex x + Current.vertex y) /
        highTemperatureSum left right T β 0 := by
  rw [expectation_eq_highTemperatureSum]
  congr 2
  funext v
  simp [Current.vertex, Pi.single_apply, apply_ite (Nat.cast : ℕ → ZMod 2)]

/-- The finite Simon inequality for the zero-field two-point function across a vertex cut. -/
theorem expectation_pair_simon_le (left right : E → V) (W : Finset V) (T : Finset E)
    {β : ℝ} (hβ : 0 ≤ β) {a z : V} (ha : a ∈ W) (hz : z ∉ W) :
    expectation T (edgeExponents left right) (fun _ => β) (Pi.single a 1 + Pi.single z 1) ≤
      Real.tanh β * ∑ e ∈ crossingEdges left right W T,
        expectation (innerEdges left right W T) (edgeExponents left right) (fun _ => β)
          (Pi.single a 1 + Pi.single (crossingInside left right W e) 1) *
        expectation T (edgeExponents left right) (fun _ => β)
          (Pi.single (crossingOutside left right W e) 1 + Pi.single z 1) := by
  let S := innerEdges left right W T
  have hS := highTemperatureSum_pos left right S hβ
  have hT := highTemperatureSum_pos left right T hβ
  have sum_div (D : Finset E) (f : E → ℝ) (c : ℝ) :
      (∑ e ∈ D, f e / c) = (∑ e ∈ D, f e) / c := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [expectation_pair_eq_highTemperatureSum, div_mul_div_comm]
  rw [sum_div, ← mul_div_assoc,
    ← mul_div_mul_right (highTemperatureSum left right T β (Current.vertex a + Current.vertex z))
      (highTemperatureSum left right T β 0) hS.ne',
    mul_comm (highTemperatureSum left right T β 0) (highTemperatureSum left right S β 0)]
  exact (div_le_div_iff_of_pos_right (mul_pos hS hT)).2
    (highTemperatureSum_simon_mul left right W T hβ a z ha hz)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
