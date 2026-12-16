module

public import UniqueCFT.Observation.MaskGrid
public import UniqueCFT.Observation.PriorityReplacement
public import UniqueCFT.Observation.TilingIndex

/-! Coupled masked contrasts on the dyadic grid. All three stages use
the same boundary, spatial masks and ordering. Only the likelihood
model changes when localizing and correcting its parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory ProbabilityTheory Finset

/-- Signed log likelihoods as functions of the visible physical region
and the sample of the underlying field and the two noises. -/
structure MaskedContrast (N M K : ℕ) (Ω : Type*) where
  full : Set Space → Ω → ℝ
  localized : Position → Set Space → Ω → ℝ
  corrected : Position → Set Space → Ω → ℝ

namespace MaskedContrast

variable {N M K : ℕ} {Ω : Type*} (D : MaskedContrast N M K Ω)

/-- The corrected observable at a physical cell, before division by 2h. -/
def correctedIncrement (p : ↥(grid N K)) : Ω → ℝ :=
  averageIncrement (D.corrected p ∘ (gridMask N M K).region) p

variable [MeasurableSpace Ω] (s : Scale) (μ : Measure Ω) (F : Ω → ℝ)

/-- Extend the records by zero outside the grid so they can be consumed
by the layer enumeration. -/
def cell (p : Position) : Cell :=
  if hp : p ∈ grid N K then
    s.priorityCell μ F (D.full ∘ (gridMask N M K).region)
      (D.localized p ∘ (gridMask N M K).region)
      (D.corrected p ∘ (gridMask N M K).region) ⟨p, hp⟩
  else ⟨0, 0, 0⟩

theorem cell_eq (p : ↥(grid N K)) :
    D.cell s μ F p = s.priorityCell μ F (D.full ∘ (gridMask N M K).region)
      (D.localized p ∘ (gridMask N M K).region) (D.corrected p ∘ (gridMask N M K).region) p := by
  rw [cell, dite_eq_left p.property]

theorem cell_corrected (p : ↥(grid N K)) :
    (D.cell s μ F p).corrected = covariance (D.correctedIncrement p) F μ / (2 * s.h) := by
  rw [D.cell_eq]
  rfl

theorem cell_frozen (p : ↥(grid N K)) (hp : p.val ∈ frozen N M K) :
    D.cell s μ F p = ⟨0, 0, 0⟩ := by
  rw [D.cell_eq]
  simp [Scale.priorityCell, gridMask_frozen _ hp]

/-- The full likelihood contrast and the exterior-only contrast on the
original coupling. Each grid record stores its three covariances. -/
def table : Table :=
  gridTable N M K (covariance (D.full (cube (2 ^ K))) F μ)
    (covariance (D.full (gridMask N M K).boundary) F μ / (2 * s.h)) (D.cell s μ F)

variable {μ F}

/-- The raw terms telescope on the physical grid for each step size.
No independence or error hypothesis is needed. -/
theorem telescope [IsFiniteMeasure μ] (hN : 0 < N)
    (hL : ∀ S, MemLp (D.full ((gridMask N M K).region S)) 2 μ) (hF : MemLp F 2 μ) :
    let T := D.table s μ F
    T.covariance / (2 * s.h) = T.boundary + (T.core.total + ∑ i, (T.outer i).total) := by
  let a := covariance (D.full (cube (2 ^ K))) F μ
  let b := covariance (D.full (gridMask N M K).boundary) F μ / (2 * s.h)
  apply Table.telescope _ (gridEquiv N M K a b (D.cell s μ F)) s.h
    (L := D.full ∘ (gridMask N M K).region) hL hF
  · rw [Function.comp_apply, gridMask_univ hN]
    rfl
  · rw [Function.comp_apply, Mask.region_empty]
    rfl
  · intro i
    rw [gridTable_cell, D.cell_eq]
    rfl

/-- The exact signed sum used in the concrete grid-table constructor. -/
theorem telescope_grid [IsFiniteMeasure μ] (hN : 0 < N)
    (hL : ∀ S, MemLp (D.full ((gridMask N M K).region S)) 2 μ) (hF : MemLp F 2 μ) :
    covariance (D.full (cube (2 ^ K))) F μ / (2 * s.h) =
      covariance (D.full (gridMask N M K).boundary) F μ / (2 * s.h) +
        ∑ p ∈ grid N K, (D.cell s μ F p).raw := by
  rw [← gridTable_total N M K (covariance (D.full (cube (2 ^ K))) F μ)
    (covariance (D.full (gridMask N M K).boundary) F μ / (2 * s.h)) (D.cell s μ F)]
  exact D.telescope s hN hL hF

end MaskedContrast

end UniqueCFT.Observation.Tiling
end
