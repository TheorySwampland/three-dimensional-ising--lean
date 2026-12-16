module

public import UniqueCFT.Lattice.Inner.Polygon.Tip
public import UniqueCFT.Entropy.Inner.Polygon.Cost
import Mathlib.Tactic.Linarith

/-! Turning a common-cap comparison into a bound on the original
time-smoothed tip. A probability law on labels allows the polygon
radius to be averaged, with no selection of a single good label. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon

/-- Geometry for one order and one front length. The label chooses
the outer radius, while the logarithmic time chooses the disk radius.
Only the inclusion of the left tube is required here. -/
structure CapTrial (v : ℝ) where
  labels : ProbabilityMeasure ℝ
  body : ℝ → ℝ → Set ℂ
  length : ℝ → ℝ → ℝ
  valid : ∀ᵐ x ∂labels.toMeasure, ∀ t,
    IsOpen (body t x) ∧ length t x ∈ Icc 0 (v * exp t) ∧
      tube (exp t) (-(length t x)) 0 ⊆ body t x

namespace CapTrial
variable {v α σ η : ℝ} (T : CapTrial v)

/-- Product law for the physical time shift and the independent label. -/
def law (α : ℝ) := (timeMeasure α).prod T.labels.toMeasure

/-- Horizontal root deficit on the initial circular edge. -/
def edge (ν : CriticalState) (η t : ℝ) (p : ℝ × ℝ) :=
  edgeCost (planeEntropy ν) (exp (t+p.1)) (T.body (t+p.1) p.2) η

/-- The second cost compares the larger body to the short tube. -/
def seam (ν : CriticalState) (η t : ℝ) (p : ℝ × ℝ) :=
  seamCost (planeEntropy ν) (exp (t+p.1)) (T.length (t+p.1) p.2)
    (T.body (t+p.1) p.2) η

theorem tip_le (ν : CriticalState) (hα : 0 < α) (hv : 0 ≤ v)
    (hσ : 0 ≤ σ) (hση : σ ≤ η) (hη : η ≤ π/2) (t : ℝ)
    (hi : Integrable (T.edge ν η t) (T.law α)) (hj : Integrable (T.seam ν η t) (T.law α)) :
    residualMean ν α (tipWeight σ) t v ≤
      2 * (∫ p, T.edge ν η t p ∂T.law α) + 2 * σ * ∫ p, T.seam ν η t p ∂T.law α := by
  have : IsProbabilityMeasure (timeMeasure α) := timeMeasure.probability hα
  let F := fun s => residual ν (tipWeight σ) v (t+s)
  have hf : Integrable F (timeMeasure α) :=
    (timeMeasure.integrable_iff hα F).mpr (residual_weighted ν hα (tipTest σ) hv t)
  have hk := hf.comp_fst T.labels.toMeasure
  have he : residualMean ν α (tipWeight σ) t v = ∫ p, F p.1 ∂T.law α := by
    rw [residualMean, ← timeMeasure.smooth hα, law, integral_prod _ hk]
    simp only [integral_const, probReal_univ, one_smul, F]
  rw [he, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _)]
  refine integral_mono_ae hk ((hi.const_mul _).add (hj.const_mul _)) ?_
  have hlabels : ∀ᵐ p ∂T.law α, ∀ s,
      IsOpen (T.body s p.2) ∧ T.length s p.2 ∈ Icc 0 (v * exp s) ∧
        tube (exp s) (-(T.length s p.2)) 0 ⊆ T.body s p.2 :=
    Measure.quasiMeasurePreserving_snd.ae T.valid
  filter_upwards [hlabels] with p hp
  obtain ⟨ha,hl,ht⟩ := hp (t+p.1)
  exact residual_le_cost (planeStripEntropy ν) (exp_pos _) hl.1 hl.2 ha ht hσ hση hη

end CapTrial

end UniqueCFT.Selection.FiniteArm
end
