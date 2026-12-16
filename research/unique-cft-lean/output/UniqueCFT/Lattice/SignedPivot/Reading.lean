module

public import UniqueCFT.Lattice.Signed.Window
public import UniqueCFT.Lattice.Mixing.GermMoment

/-! The two readings refer to exactly the same pair of records at
reciprocal integer mesh. A finite family is chosen before the signed
test. Only its coefficients can depend on that test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

def inner (n : ℕ) := box n
def outer (n : ℕ) := box (3*n) \ box (2*n)

def Replaces (ν : CriticalState) (p : NormalizationTest) (n : ℕ → ℕ)
    (A B : ℕ → Finset Site) (l r ε : ℝ) : Prop :=
  ∃ (m : ℕ) (K : ℝ) (f : Fin m → RealTest), 0 < K ∧ (∀ i, WindowTest l r (f i)) ∧
    ∀ᶠ j in atTop, ∀ F : SpinConfiguration → ℝ, SpinLocal (A (n j)) F →
      (∀ σ, |F σ| ≤ 1) → (∀ σ, F (fun i => !σ i) = - F σ) →
      ∃ c : Fin m → ℝ, (∀ i, |c i| ≤ K) ∧
        (∫ σ, |recordPrediction ν.val (A (n j)) (B (n j)) F σ -
          ∑ i, c i * sinhReading ν p (n j) (f i) σ| ∂ν.val.toMeasure) ≤ ε

def FiniteReadings (ν : CriticalState) (p : NormalizationTest) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ → ℕ, StrictMono k ∧
      Replaces ν p (n ∘ k) inner outer 2 3 ε ∧
      Replaces ν p (n ∘ k) outer inner (1/2) 1 ε

end UniqueCFT.SignedPivot
end
