module

public import NonzeroQFT.ContactControl
public import NonzeroQFT.HermiteCompactness
import NonzeroQFT.ContactWick
import NonzeroQFT.CurrentStep
import NonzeroQFT.BalancedContactWitness
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio

/-! Exclusion of collision mass on arbitrary increasing sequences of radii. -/

@[expose] public section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter

/-- The energy and MMS bounds give a common linear modulus for the fraction
of susceptibility in every smaller cube. -/
theorem exists_linear_susceptibility_modulus (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ r R : ℕ, 0 < r → r ≤ R →
      boxSusceptibility ν r / boxSusceptibility ν R ≤ C * ((r : ℝ) / R) := by
  obtain ⟨C, hC, h⟩ := ν.hasEnergyBound.exists_susceptibility_linear_ratio ν.selectionMMS
  refine ⟨C, hC, ?_⟩
  intro r R hr hrR
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans_le hrR)
  have hratio := h r R hr hrR
  rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr hr) hR] at hratio
  rw [← mul_div_assoc, div_le_div_iff₀ (ν.boxSusceptibility_pos R) hR]
  linarith only [hratio]

/-- Every joint limit along the selection probe has zero collision mass.
The linear modulus works on the original radii and survives any refining filter. -/
theorem noDiagonalMass_of_selection {ν : CriticalState} {N : ℕ → ℕ}
    {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hN : StrictMono N) (hp : ∀ j, 0 < N j) (hle : l ≤ atTop)
    (hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l) :
    NoDiagonalMass M := by
  obtain ⟨C, hC, hratio⟩ := exists_linear_susceptibility_modulus ν
  apply hconv.noDiagonalMass hle (isMesh_inverseScale hN hp).1
  intro n R ε hε
  exact (hasFreeBoxWickBound criticalBeta_nonneg).compactContactExclusion_of_rate
    ν N hp hN.tendsto_atTop (fun t => C * t)
    (fun _ _ h => mul_le_mul_of_nonneg_left h hC.le) (mul_zero C)
    (continuousAt_const.mul continuousAt_id) (fun j r => hratio r (N j)) n R hε

end IsingI
