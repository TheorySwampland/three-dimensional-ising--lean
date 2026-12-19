module

public import StressTensor.IsingIII.Covariance.Slice.Lattice
public import StressTensor.IsingIII.Covariance.Slice.Cell
public import StressTensor.IsingIII.Covariance.Slice.Rotation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The lattice plane at integer height n becomes the plane at unit
physical height. Its area supplies two powers of the mesh and the two
stress insertions supply six inverse powers. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Slice

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ} {A D : Tensor}

/-- The third coordinate rounds exactly at reciprocal mesh. -/
theorem round_lift (n : ℕ) (p : ℝ × ℝ) :
    roundSite (n : ℝ)⁻¹ (liftPoint p) = planeSite n (roundPlane (n : ℝ)⁻¹ p) := by
  funext i
  fin_cases i <;> simp [roundSite, liftPoint, planeSite, roundPlane, div_inv_eq_mul]

theorem integral_sampledPlane {g : Site → ℝ} {n : ℕ} (hn : 0 < n)
    (hs : Summable (fun p => |g (planeSite n p)|)) :
    Integrable (sampledPlane g (n : ℝ)⁻¹) volume ∧
    (∫ p, sampledPlane g (n : ℝ)⁻¹ p) = (n : ℝ) ^ 4 * ∑' p, g (planeSite n p) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : Summable (fun p => |g (planeSite n p) / (n : ℝ)⁻¹ ^ 6|) := by
    simpa only [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ)⁻¹ ^ 6)] using
      hs.div_const ((n : ℝ)⁻¹ ^ 6)
  obtain ⟨hi, he⟩ := integral_roundPlane (inv_pos.mpr hp) _ h
  unfold sampledPlane
  simp only [round_lift]
  refine ⟨hi, he.trans ?_⟩
  rw [tsum_div_const, inv_pow, inv_pow, div_inv_eq_mul]
  field_simp

/-- The plane sum has a universal inverse-fourth-power leading term.
Every direction in each transverse plane is included, with no cutoff. -/
theorem tendsto_plane (ht : HasStressTwoPoint ν z ℓ C K)
    (hA : A.IsSymm) (htA : A.trace = 0) (hD : D.IsSymm) (htD : D.trace = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 4 *
        ∑' p : ℤ × ℤ, latticeCovariance ν ℓ A D (planeSite n p)) atTop
      (𝓝 (Real.pi * C / 4 * contract A (tt (Pi.single 2 1) D))) := by
  obtain ⟨B, hB, hb⟩ := decay ht hA htA hD htD
  have hi (n : ℕ) (hn : 0 < n) := integral_sampledPlane hn (summable_plane ht A D n)
  have hn := eventually_gt_atTop (0 : ℕ)
  have hm := hn.mono fun n h => (hi n h).1.aestronglyMeasurable
  have hl := tendsto_integral_filter_of_dominated_convergence _ hm
    (hn.mono fun n h => Eventually.of_forall
      (sampledPlane_bound hB hb (inv_pos.mpr (Nat.cast_pos.mpr h))))
    (integrable_tail.const_mul (B * 2 ^ 6))
    (Eventually.of_forall (tendsto_sampledPlane ht hA htA hD htD))
  rw [← integral_third C hA htA hD htD]
  exact hl.congr' (hn.mono fun n h => (hi n h).2)

end StressTensor.IsingIII.Covariance.Slice
end
