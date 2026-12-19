module

public import StressTensor.IsingIII.TTT.Wick.Vertex

/-! Swapping the two half-edge labels at one scalar vertex exchanges
the two second-derivative modes. Its weighted sum is unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Matrix
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- Reindex modes by the choice of outgoing leg. -/
def orient (b : Bool) (m : Index) : Index :=
  (if b then Equiv.swap 1 2 else Equiv.refl Index) m

theorem orient_twice (b : Bool) (m : Index) : orient b (orient b m) = m := by
  cases b <;> fin_cases m <;> rfl

theorem scalarOut_orient (b : Bool) (i m : Index) :
    scalarOut i (orient b m) = if b then scalarIn i m else scalarOut i m := by
  cases b <;> fin_cases m <;> rfl

theorem scalarIn_orient (b : Bool) (i m : Index) :
    scalarIn i (orient b m) = if b then scalarOut i m else scalarIn i m := by
  cases b <;> fin_cases m <;> rfl

theorem scalarWeight_orient (A : Tensor) (b : Bool) (i m : Index) :
    scalarWeight A i (orient b m) = scalarWeight A i m := by
  cases b <;> fin_cases m <;> rfl

/-- The two leg labels are interchangeable for every function of the
derivative mode, even when it depends on the other vertices. -/
theorem scalarFold_orient (A : Tensor) (b : Bool) (f : Index → Index → ℝ) :
    scalarFold A (fun i m => f i (orient b m)) = scalarFold A f := by
  apply Finset.sum_congr rfl
  intro i _
  have he : (∑ m, scalarWeight A i (orient b m) * f i (orient b m)) =
      ∑ m, scalarWeight A i m * f i m :=
    Equiv.sum_comp (if b then Equiv.swap 1 2 else Equiv.refl Index)
      (fun m => scalarWeight A i m * f i m)
  simpa only [scalarWeight_orient] using he

end StressTensor.IsingIII.TTT.Wick
end
