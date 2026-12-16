module

public import UniqueCFT.Lattice.Mixing.Flip
public import UniqueCFT.Lattice.Mirror.Doubled
public import UniqueCFT.Lattice.Wiring.Connection
import Mathlib.Tactic.Ring

/-! Passing between fair-spin normalization and the finite Gibbs law. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph
open UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [decV : DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (D : Finset V)

lemma spinAvg_eq_average (F : (V → Bool) → ℝ) :
    spinAvg (fun σ => weight g D σ * F σ) =
      g.Z D 0 * DSS.average (Wiring.couplingOn g D) 0 F := by
  obtain rfl := Subsingleton.elim decV (fun a b : V => Classical.propDecidable (a = b))
  classical
  have hz := (DSS.part_pos (Wiring.couplingOn g D) 0).ne'
  unfold DSS.part at hz
  rw [← zeroPartition g 0 D, weight_eq, Wiring.fieldWeight_eq_mass, spinAvg, spinAvg,
    DSS.average, DSS.part, div_mul_eq_mul_div]
  congr 1
  exact (mul_div_cancel₀ _ hz).symm

lemma spinAvg_eq_average_univ (F : (V → Bool) → ℝ) :
    spinAvg (fun σ => weight g Finset.univ σ * F σ) =
      g.Z Finset.univ 0 * DSS.average (IsingI.Harnack.coupling g) 0 F := by
  rw [spinAvg_eq_average, Wiring.couplingOn_univ]

end UniqueCFT.Mixing

end
