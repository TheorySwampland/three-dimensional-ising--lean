module

public import UniqueCFT.Conformal.Radial.TurnAction

/-! Cartesian tensor families of arbitrary rank on the radial sphere.
Symmetry, vanishing pair traces and covariance under coordinate rotations
are independent of energy, primarity and spin reversal. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

abbrev Index (n : ℕ) := Fin n → Fin 3

variable {n : ℕ} {E : Type*}

/-- All indices are interchangeable. -/
def Symmetric (J : Index n → E) : Prop :=
  ∀ (v : Index n) (σ : Equiv.Perm (Fin n)), J (v ∘ σ) = J v

/-- Contracting any two distinct slots gives zero. -/
def Tracefree [AddCommMonoid E] (J : Index n → E) : Prop :=
  ∀ (v : Index n) (k l : Fin n), k ≠ l →
    (∑ a : Fin 3, J (Function.update (Function.update v k a) l a)) = 0

/-- Rotate each basis vector in the polarization. The physical angle is 2t. -/
def rotate [AddCommMonoid E] [Module ℝ E] (i j : Fin 3) (t : ℝ)
    (J : Index n → E) (v : Index n) : E :=
  ∑ w : Index n, (∏ k, planeTurn i j t (axis (v k)) (w k)) • J w

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- Proper rotations alone are prescribed. -/
def Covariant (hμ : IsSubsequentialScalingLimit ν p a μ) (J : Index n → Space μ) : Prop :=
  ∀ i j : Fin 3, i < j → ∀ t v, turn hμ i j t (J v) = rotate i j t J v

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
