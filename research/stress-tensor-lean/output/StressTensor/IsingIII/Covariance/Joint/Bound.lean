module

public import StressTensor.IsingIII.Covariance.Scaled
import StressTensor.Contact.Test

/-! A joint window is compact in its base point. Its relative-coordinate
remainder can grow quadratically outside every compact set. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

/-- A continuous window after subtraction, in base and displacement coordinates. -/
structure Controlled (F : Point 2 × Point 2 → ℝ) : Prop where
  continuous : Continuous F
  support : ∃ S : Set (Point 2), IsCompact S ∧ ∀ y ∉ S, ∀ x, F (y, x) = 0
  bound : ∃ M : ℝ, 0 < M ∧ ∀ y x, |F (y, x)| ≤ M * min (radius x ^ 4) (1 + radius x ^ 2)

/-- One term of the double series. The two cell volumes cancel the
scaling factors of the two stresses. -/
def table (g : Site → ℝ) (F : Point 2 × Point 2 → ℝ) (a : ℝ) (z : Site × Site) : ℝ :=
  g z.2 * F (latticePoint a z.1, latticePoint a z.2)

/-- The lattice values as a function on the full product space. -/
def step (g : Site → ℝ) (F : Point 2 × Point 2 → ℝ) (a : ℝ) (p : Point 2 × Point 2) : ℝ :=
  table g F a (roundSite a p.1, roundSite a p.2) / a ^ 6

variable {g : Site → ℝ} {F : Point 2 × Point 2 → ℝ} {a : ℝ}

theorem step_eq (g : Site → ℝ) (F : Point 2 × Point 2 → ℝ) (a : ℝ)
    (p : Point 2 × Point 2) :
    step g F a p = scaledSample g (fun x => F (latticePoint a (roundSite a p.1), x)) a p.2 := by
  simp only [step, table, scaledSample, div_mul_eq_mul_div]

theorem summable_table (hg : ∃ B : ℝ, 0 < B ∧ ∀ z : Site, |g z| ≤ B / (1 + radius (latticePoint 1 z)) ^ 6)
    (hF : Controlled F) (ha : 0 < a) : Summable (fun z => |table g F a z|) := by
  obtain ⟨S, hS, hoff⟩ := hF.support
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  obtain ⟨M, hM, hb⟩ := hF.bound
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun m => ?_, ?_⟩
  · exact summable_sample (f := fun x => F (latticePoint a m, x)) hg hM (hb _) ha
  refine summable_of_ne_finset_zero (s := Contact.physicalBox R a) fun m hm => ?_
  have hx : latticePoint a m ∉ S := fun h => hm (Contact.mem_physicalBox ha (hR _ h))
  simp only [table, hoff _ hx, mul_zero, abs_zero, tsum_zero]

end StressTensor.IsingIII.Covariance.Joint
end
