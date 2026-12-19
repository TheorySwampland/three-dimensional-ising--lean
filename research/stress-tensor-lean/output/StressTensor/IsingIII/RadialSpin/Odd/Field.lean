module

public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Derivative.Main

/-! Two-index currents on one magnetic sphere. The extra reflection
sign only enters the charge on a single magnetic insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ)

abbrev Field (μ : FieldLaw) := Fin 3 → Fin 3 → Space μ

def entries (W : Tensor →ₗ[ℝ] Space μ) : Field μ :=
  fun i j => W (Matrix.single i j 1)

/-- The equations used away from collisions, at an arbitrary radial degree. -/
structure Conserved (d : ℝ) (J : Field μ) : Prop where
  symm : ∀ i j, J i j = J j i
  mode : ∀ i j, Mode hs d (J i j)
  div : ∀ j, (∑ i, descendant hμ hs d (axis i) (J i j)) = 0

/-- Only coordinate reflections are needed in the spin-two charge argument. -/
structure OddCurrent (ε : ℝ) (J : Field μ) : Prop extends Conserved hμ hs 3 J where
  sign : ε = 1 ∨ ε = -1
  odd : ∀ i j, spin hμ (J i j) = -J i j
  mirror : ∀ k i j, reflect hμ (axis k) (J i j) =
    (ε * (if k = i then -1 else 1 : ℝ) * (if k = j then -1 else 1 : ℝ)) • J i j

/-- The common flux against a bounded radial insertion and two test readings. -/
def moment (d : ℝ) (J : Field μ) (s : ℝ) (χ : RealTest) (F G : Ambient μ)
    (w : Point 2 → ℝ) (j : Fin 3) : ℝ :=
  ∑ i, ∫ x, bind (insertAt hμ hs d (J i j) x s) F G * (w x * partialTest i χ x)

def rotation (d : ℝ) (J : Field μ) (s : ℝ) (χ : RealTest) (F G : Ambient μ)
    (i j : Fin 3) : ℝ :=
  moment hμ hs d J s χ F G (fun x => x i) j -
    moment hμ hs d J s χ F G (fun x => x j) i

def dilation (J : Field μ) (s : ℝ) (χ : RealTest) (F G : Ambient μ) : ℝ :=
  ∑ j, moment hμ hs 3 J s χ F G (fun x => x j) j

end StressTensor.IsingIII.RadialSpin.Odd
end
