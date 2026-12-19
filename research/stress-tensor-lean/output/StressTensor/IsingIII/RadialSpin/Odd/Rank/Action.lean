module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
public import StressTensor.Unitarity.Action

/-! Infinitesimal coordinate rotations on an array of tensor entries.
The sum acts on one index at a time, in physical angular units. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open StressTensor.Unitarity

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def action (i j : Fin 3) (T : Index n → E) (v : Index n) : E :=
  ∑ k : Fin n, slot i j (v k) (fun r => T (Function.update v k r))

def casimir (T : Index n → E) (v : Index n) : E :=
  -action 0 1 (action 0 1 T) v - action 0 2 (action 0 2 T) v - action 1 2 (action 1 2 T) v

structure Acts (A : Angular E) (T : Index n → E) : Prop where
  x : ∀ v, A.X (T v) = action 0 1 T v
  y : ∀ v, A.Y (T v) = action 0 2 T v
  z : ∀ v, A.Z (T v) = action 1 2 T v

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
