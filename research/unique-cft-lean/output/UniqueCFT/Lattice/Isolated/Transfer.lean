module

public import UniqueCFT.Lattice.Isolated.Conditional
public import UniqueCFT.Lattice.Isolated.Tail

/-! The isolated-window comparison on every actual tangent. The two
continuous test regions may be chosen before taking the mesh limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep PulseWord.Algebra Planar
open Entropy.Isolated (eraseCost)
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter Set

variable {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)

theorem smallTail_open (ν : CriticalState) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (B : Set ℂ) (hB : IsOpen B) (hb : Bornology.IsBounded B) : SmallTail ν N B :=
  smallTail ν hN ⟨hB.measurableSet,hb⟩

include hμ hN ha

theorem transfer {X Y A₀ A B₁ B : Set ℂ}
    (hX : IsOpen X) (hx : Bornology.IsBounded X) (hY : IsOpen Y) (hy : Bornology.IsBounded Y)
    (h₀ : IsOpen A₀) (h₀' : Bornology.IsBounded A₀) (hA : IsOpen A) (hne : A.Nonempty)
    (h₁ : IsOpen B₁) (hne' : B₁.Nonempty) (hB : IsOpen B) (hb : Bornology.IsBounded B)
    (hxy : closure X ⊆ Y) (hy1 : closure Y ⊆ B₁) (h1b : closure B₁ ⊆ B)
    (hx0 : closure X ⊆ A₀) (h0a : closure A₀ ⊆ A) (h0b : A₀ ⊆ B)
    {z : ℝ} (hz : z < mutualInfo (vacuum globalGerm μ.toMeasure) (D.net X) (D.net A).commutant -
      mutualInfo (vacuum globalGerm μ.toMeasure) (D.net Y) (D.net B₁).commutant) :
    ∀ᶠ n in atTop,
      z < eraseCost (planeEntropy ν) (magnify (N n) A₀) (magnify (N n) X) -
        eraseCost (planeEntropy ν) (magnify (N n) B) (magnify (N n) X) :=
  transfer_of_tail D hμ hN ha hX hx hY hy h₀ h₀' hA hne h₁ hne' hB hb
    hxy hy1 h1b hx0 h0a h0b (smallTail_open ν hN _ hB hb) hz

end UniqueCFT.Isolated
end
