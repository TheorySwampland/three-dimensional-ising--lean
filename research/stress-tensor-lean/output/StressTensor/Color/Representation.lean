module

public import StressTensor.Color.Orbit
public import StressTensor.Cone.Insertion
public import StressTensor.ParityBridge.Fourier
public import UniqueCFT.Lattice.Even.WickIntegral

/-! A branch of the separated magnetic kernel between two sphere states.
The integration variables are always the original chamber points. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial UniqueCFT.Sampling StressTensor.Cone StressTensor.Separation

variable {μ : FieldLaw} {Δ : ℝ} {n : ℕ}

def branch (E : MatrixElement) (f : Fin n → RealTest) (σ : Fin n → Fin 4)
    (z : Config 2 n) : ℝ :=
  (∏ i, f i (z i)) * E (List.ofFn (fun i => act (σ i) (z i)))

/-- Representation on disjoint windows in the open annulus between
the two states. Each chosen reflected family is itself disjoint. -/
def Represents (hs : IsScaleCovariant μ Δ) (t : ℝ) (x y : Space μ)
    (E : MatrixElement) (R : ℝ := 1) : Prop :=
  ∀ {n : ℕ} (f : Fin n → RealTest), (∀ i, Probe (f i)) →
    (∀ i, tsupport ⇑(f i) ⊆ outside (Real.exp (-t)) ∩ inside 1) →
    (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) →
    ∀ σ : Fin n → Fin 4,
    (∀ i j, i ≠ j →
      Disjoint (tsupport ⇑(image (σ i) (f i))) (tsupport ⇑(image (σ j) (f j)))) →
      Integrable (branch E f σ) (configurationVolume R n) ∧
      sandwich hs t x y (fun ω => ∏ i, ω (image (σ i) (f i))) =
        ∫ z, branch E f σ z ∂configurationVolume R n

theorem selected_disjoint {f : Fin n → RealTest} (hf : ∀ i, Probe (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (σ : Fin n → Fin 4) :
    ∀ i j, i ≠ j → Disjoint (tsupport ⇑(image (σ i) (f i))) (tsupport ⇑(image (σ j) (f j))) := by
  intro i j hij
  exact image_disjoint hf hd (show (i, σ i) ≠ (j, σ j) from fun h => hij (congrArg Prod.fst h))

end StressTensor.Color
end
