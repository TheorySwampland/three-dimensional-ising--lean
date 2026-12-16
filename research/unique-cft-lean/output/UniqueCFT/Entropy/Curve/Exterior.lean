module

public import UniqueCFT.Entropy.Curve.Increment
import Mathlib.Tactic.Ring

/-! Reading a further spin record at a complete exterior. The
definition only uses finite observations, via the complementary
regions before and after registering the spins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set

variable (S : Finset Site → Finset Site → ℝ) (N : ℝ) (P X T D V : Set ℂ)

def exteriorRead (S : Finset Site → Finset Site → ℝ) (N : ℝ) (P X T : Set ℂ) :=
  pinEntropy S N P (X ∪ T) - pinEntropy S N (P ∪ T) X

theorem exteriorRead_chain :
    exteriorRead S N P X (D ∪ T) =
      exteriorRead S N P (X ∪ T) D + exteriorRead S N (P ∪ D) X T := by
  unfold exteriorRead
  rw [union_assoc P D T,union_assoc X T D,union_comm T D]
  ring

theorem exteriorRead_sub :
    exteriorRead S N P X T - exteriorRead S N P (X ∪ V) T =
      increment S N (P ∪ T) X P (X ∪ T) V := by
  unfold exteriorRead increment conditionalEntropy
  rw [union_right_comm X V T]
  ring

end UniqueCFT.Entropy.Sweep.Curve
end
