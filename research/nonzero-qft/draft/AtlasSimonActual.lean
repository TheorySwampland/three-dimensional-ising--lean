import AtlasCriticalSharpness
import AtlasSimonMass

/-! Absolute linear susceptibility growth from the critical Simon inequality. -/

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

theorem boxSusceptibility_linear_lower_critical_of_atlas (ν : CriticalState) (n : ℕ) :
    (n : ℝ) / 6 ≤ boxSusceptibility ν n := by
  apply boxSusceptibility_linear_lower_of_critical_simonMass ν _ n
  intro r _
  rw [← atlas_phiIsing_box_eq_simonBoxMass, criticalBeta_eq_atlas_isingFK_betaC]
  apply StatMech.FrontierA.phiIsing_ge_one_at_isingFK_betaC (by decide : 2 ≤ (3 : ℕ))
  change (0 : Site) ∈ box r
  simp [box, Int.neg_nonpos_of_nonneg (Int.natCast_nonneg r)]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
