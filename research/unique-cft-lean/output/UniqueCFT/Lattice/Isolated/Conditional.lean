module

public import UniqueCFT.Lattice.Isolated.Average
public import UniqueCFT.Lattice.Isolated.Lower
public import UniqueCFT.Lattice.Isolated.Upper

/-! Combining the two separated finite-window comparisons. Only the
negative reading uses a slightly enlarged test. The inner and outer
comparison windows need not be nested in the continuum. -/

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

include hμ hN ha

theorem transfer_of_tail {X Y A₀ A B₁ B : Set ℂ}
    (hX : IsOpen X) (hx : Bornology.IsBounded X) (hY : IsOpen Y) (hy : Bornology.IsBounded Y)
    (h₀ : IsOpen A₀) (h₀' : Bornology.IsBounded A₀) (hA : IsOpen A) (hne : A.Nonempty)
    (h₁ : IsOpen B₁) (hne' : B₁.Nonempty) (hB : IsOpen B) (hb : Bornology.IsBounded B)
    (hxy : closure X ⊆ Y) (hy1 : closure Y ⊆ B₁) (h1b : closure B₁ ⊆ B)
    (hx0 : closure X ⊆ A₀) (h0a : closure A₀ ⊆ A) (h0b : A₀ ⊆ B)
    (ht : SmallTail ν N B) {z : ℝ} (hz : z < mutualInfo (vacuum globalGerm μ.toMeasure) (D.net X) (D.net A).commutant -
      mutualInfo (vacuum globalGerm μ.toMeasure) (D.net Y) (D.net B₁).commutant) :
    ∀ᶠ n in atTop,
      z < eraseCost (planeEntropy ν) (magnify (N n) A₀) (magnify (N n) X) -
        eraseCost (planeEntropy ν) (magnify (N n) B) (magnify (N n) X) := by
  have hf := finite D hμ hY hy h₁ hne' hy1
  have hw : Window X := ⟨hX.measurableSet,hx⟩
  exact average_transfer hN ⟨h₀.measurableSet,h₀'⟩ ⟨hB.measurableSet,hb⟩ hw
    (subset_closure.trans hx0) h0b ht
    (fun _ => lower D hμ hN ha hX hx h₀ h₀' hA hne hx0 h0a)
    (fun L _ => upper D hμ hN ha hw hY hy h₁ hB hb hxy hy1 h1b L hf) hz

end UniqueCFT.Isolated
end
