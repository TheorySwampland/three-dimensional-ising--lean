module

public import StressTensor.Contact.Template
public import UniqueCFT.Lattice.Signed.Prediction
import NonzeroQFT.AtlasUpperCubeGeometry

/-! At a microscopic cutoff no conditioning is needed. Larger cutoffs use
the actual conditional expectation on a complete cubical boundary. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Mixing UniqueCFT.Report.Response
open UniqueCFT.Transfer (shell mem_shell separates_shell)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

variable (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor) (s : ℕ)

def templatePrediction : SpinConfiguration → ℝ :=
  if s ≤ 1 then fun σ => contract (latticeTensor ℓ σ 0) A
  else recordPrediction ν.val (box 1) (shell 0 s) (fun σ => contract (latticeTensor ℓ σ 0) A)

/-- The bound is homogeneous in the full test matrix. -/
def PredictionBound (ν : CriticalState) (ℓ : ℝ × ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, ∀ M : ℝ, 0 ≤ M → ∀ A : Tensor,
    (∀ i j, |A i j| ≤ M) →
    (∫ σ, (templatePrediction ν ℓ A s σ)^2 ∂ν.val.toMeasure) ≤
      C * M^2 / (max 1 (s : ℝ))^6

theorem prediction_support {r : ℕ} (hr : 0 < r) (hs : s ≤ r) :
    SpinLocal (box r) (templatePrediction ν ℓ A s) := by
  have mono {k : ℕ} (hk : k ≤ r) : box k ⊆ box r := fun _ hx =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans hk)
  rw [templatePrediction]
  split
  · exact ((template_cubic ℓ).local_contract A).mono (mono hr)
  exact (recordPrediction_local _ _ _ _).mono ((shell_subset_box s).trans (mono hs))

theorem prediction_transfer {T : Finset Site} {H : SpinConfiguration → ℝ}
    (ht : ∀ i ∈ T, s ≤ latticeRadius i) (hh : SpinLocal T H) :
    (∫ σ, templatePrediction ν ℓ A s σ * H σ ∂ν.val.toMeasure) =
    ∫ σ, contract (latticeTensor ℓ σ 0) A * H σ ∂ν.val.toMeasure := by
  rw [templatePrediction]
  split
  · rfl
  next h =>
    exact recordPrediction_separated ν (separates_shell ν (o := 0) (s := s)
      (fun i hi => by
        rw [sub_zero]
        exact (mem_box_iff_latticeRadius_le.mp hi).trans_lt (Nat.lt_of_not_le h))
      (fun i hi => by rw [sub_zero]; exact ht i hi)) ((template_cubic ℓ).local_contract A) hh

end StressTensor.Contact
end
