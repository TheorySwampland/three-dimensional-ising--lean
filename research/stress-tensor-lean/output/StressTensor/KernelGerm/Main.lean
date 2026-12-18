module

public import StressTensor.KernelGerm.Basic
import StressTensor.KernelGerm.Test
import StressTensor.KernelScale.Normalized
import StressTensor.Kernel.Cylinder

/-! Strong transport of three-dimensional record projections.
A local cylinder is eventually sampled in the prescribed spin record.
Testing a bounded weak residual by a local event and a remote cylinder
reduces to projections on slightly larger magnetic regions via an
annular sensor. Rectangle totality then identifies the entire residual. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelGerm

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT UniqueCFT.Transfer UniqueCFT.Entropy.Kosaki
open UniqueCFT.Coupling (localField_le)
open StressTensor.KernelScale (space normalized_limit eq_zero_of_rectangles)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- A common criterion for both the full inner record and a truncated
outer record. No compatibility of cutoff speeds at infinity is required. -/
theorem limit (r : Realization ν p a μ) {A : ℕ → Finset Site} {U W : Set (Point 2)}
    (hu : IsOpen U) (hw : IsOpen W) (hd : Disjoint U W) (ht : space μ (U ∪ W) = ⊤)
    (hc : Covers a A U) (hl : Localizes r A U W) :
    GermLimit (bulkMap μ) (space μ U) (fun n => spinSpace (r.measure n) (A n)) := by
  refine normalized_limit r (recovery r hc) ?_
  intro x hx hz k hk y hy
  have h : ProjectsTo r A k x y := hy
  have ho := h.orthogonal hk.tendsto_atTop hc hz
  obtain ⟨F, hf⟩ := exists_prediction r A hx
  refine eq_zero_of_rectangles hu hw hd ht ?_
  intro s hs t ht'
  exact Kernel.zero_of_remote (localField_le U s hs)
    (fun _ hg => h.cylinder hk.tendsto_atTop hf hc hl ho hs hg) t ht'

end StressTensor.KernelGerm
end
