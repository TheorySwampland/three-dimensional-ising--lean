module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Action

/-! Coordinate actions commute with real linear maps on the entries. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open StressTensor.Unitarity

variable {n : ℕ} {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]

theorem action_map (L : E →ₗ[ℝ] D) (i j : Fin 3) (T : Index n → E) (v : Index n) :
    L (action i j T v) = action i j (fun w => L (T w)) v := by
  simp only [action, map_sum, slot, apply_ite L, map_neg, map_zero]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
