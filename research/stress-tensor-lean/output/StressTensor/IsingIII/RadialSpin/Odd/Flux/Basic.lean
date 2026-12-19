module

public import StressTensor.Ward.Test

/-! Weak conservation of a two-tensor kernel on a region containing
the derivatives of a cutoff. The first pair of indices belongs to the
current and the second pair to the stress tensor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Flux

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

abbrev Kernel := Fin 3 → Fin 3 → Fin 3 → Fin 3 → Point 2 → ℝ
abbrev Moment := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ

variable (C : Kernel) (U : Set (Point 2)) (χ : RealTest)

def LeftDiv : Prop :=
  ∀ (b i j : Fin 3) (f : RealTest), HasCompactSupport (f : Point 2 → ℝ) →
    tsupport (f : Point 2 → ℝ) ⊆ U →
    (∑ s, ∫ x, C s b i j x * partialTest s f x) = 0

def RightDiv : Prop :=
  ∀ (a b j : Fin 3) (f : RealTest), HasCompactSupport (f : Point 2 → ℝ) →
    tsupport (f : Point 2 → ℝ) ⊆ U →
    (∑ i, ∫ x, C a b i j x * partialTest i f x) = 0

/-- Linear current flux with coordinate weight a and free current index b. -/
def left : Moment :=
  fun a b i j => ∑ s, ∫ x, C s b i j x * (x a * partialTest s χ x)

/-- Linear stress flux with coordinate weight a and free stress index j. -/
def right : Moment :=
  fun a b c j => ∑ i, ∫ x, C b c i j x * (x a * partialTest i χ x)

end StressTensor.IsingIII.RadialSpin.Odd.Flux
end
