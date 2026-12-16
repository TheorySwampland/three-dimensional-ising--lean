module

public import NonGaussianQFT.Deletion.DSSVariation

/-!
# The finite separator problem

The interaction uses DSS's directed couplings. A cut witnesses separation
when all bonds crossing it have at least one endpoint in the separator.
-/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*} [Fintype V]

/-- Log partition function relative to zero field on the same graph. -/
def P (J : V → V → ℝ) (h : V → ℝ) : ℝ :=
  Real.log (part J h) - Real.log (part J 0)

/-- Bilinear form of the zero-field two-point function. -/
def pair (J : V → V → ℝ) (u v : V → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * v j * correlation J 0 i j

/-- A cut separates the sources upon deletion of the separator. -/
def Separates (J : V → V → ℝ) (F : Set V) (u v : V → ℝ) : Prop :=
  ∃ S : Set V, (∀ i, i ∉ S → u i = 0) ∧ (∀ i, i ∈ S → v i = 0) ∧
    ∀ x y, x ∈ S → y ∉ S → x ∉ F → y ∉ F → J x y = 0 ∧ J y x = 0

end IsingI.Barrier
