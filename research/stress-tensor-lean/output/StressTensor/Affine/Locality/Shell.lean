module

public import StressTensor.Affine.Locality.Reweight
public import StressTensor.Local.Screen.Markov
import Mathlib.Tactic.Ring

/-! The same signed perturbation of a separating spin record controls
both the density and its first variation. Normalizing this perturbation
uses no inverse probability of an individual spin configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open QFTModel.Ising3D UniqueCFT.Mixing UniqueCFT.Observation.Mixture
open UniqueCFT.Entropy (readPattern)
open UniqueCFT.Transfer (shell)
open StressTensor.Local.Screen
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {D A T : Finset Site} {b c : Site → ℝ} {y z : Space D}
    {d : ℝ} {o : Site} {r : ℕ} {F : State D → ℝ}

/-- One shell and one pair of reports. A is the larger support including
nearest neighbors. T contains every changed site. -/
structure Comparison (ν : CriticalState) (A T : Finset Site) (o : Site) (r : ℕ)
    (b c : Site → ℝ) (y z : Space D) (d : ℝ) : Prop where
  separated :
    ((∀ i ∈ A, latticeRadius (i - o) < r) ∧ (∀ i ∈ T, r ≤ latticeRadius (i - o))) ∨
    ((∀ i ∈ A, r < latticeRadius (i - o)) ∧ (∀ i ∈ T, latticeRadius (i - o) ≤ r))
  field : DiffersOn T b c y z
  relative : Relative ν (shell o r) b c y z d

namespace Comparison

variable (h : Comparison ν A T o r b c y z d) (hw : shell o r ⊆ stencil D)
    (hF : SpinLocal A (fun σ => F (readPattern (stencil D) σ)))

include h hw hF

theorem sum_difference :
    (∑ ω, posterior (prior ν D) (signal D c) z ω * F ω) -
      (∑ ω, posterior (prior ν D) (signal D b) y ω * F ω) =
      ∑ ω, posterior (prior ν D) (signal D b) y ω *
        (delta ν D b c (shell o r) y z (restrictRecord hw ω) * F ω) := by
  rw [← expect_read, ← expect_read, ← expect_read]
  rcases h.separated with h₁ | h₂
  · exact inner_delta ν o r h₁.1 h₁.2 h.field hF
  exact outer_delta ν o r h₂.1 h₂.2 h.field hF

theorem tangent :
    (∑ ω, posterior (prior ν D) (signal D c) z ω * F ω) -
      (∑ ω, posterior (prior ν D) (signal D b) y ω * F ω) =
      d * ((∑ ω, posterior (prior ν D) (signal D b) y ω * tilt ν b c hw y z d ω * F ω) -
           (∑ ω, posterior (prior ν D) (signal D b) y ω * F ω)) := by
  rw [h.sum_difference hw hF, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← tilt_mul hw h.relative]
  ring

theorem density (hpos : ∀ ω, 0 ≤ F ω) :
    |(∑ ω, posterior (prior ν D) (signal D c) z ω * F ω) -
      (∑ ω, posterior (prior ν D) (signal D b) y ω * F ω)| ≤
    d * ∑ ω, posterior (prior ν D) (signal D b) y ω * F ω := by
  rw [h.sum_difference hw hF, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  have hp := posterior_nonneg (prior ν D) (signal D b) (prior_nonneg ν D) (prior_total ν D) y ω
  rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (hpos ω), mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (abs_delta_le ν D b c _ y z h.relative _) (hpos ω)) hp

end Comparison

end StressTensor.Affine.Locality
end
