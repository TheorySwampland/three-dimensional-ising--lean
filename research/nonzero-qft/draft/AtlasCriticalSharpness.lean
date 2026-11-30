import NonzeroQFT.AtlasCritical
import Code.FrontierA.IsingCriticalSimonMass

/-! The comparator critical temperature in the Atlas sharpness and FK conventions. -/

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The sharpness threshold is the same inverse temperature on the cubic lattice. -/
theorem criticalBeta_eq_atlas_tildeBetaCIsing :
    criticalBeta = StatMech.Sharpness.tildeBetaCIsing 3 := by
  rw [criticalBeta_eq_atlas_betaC]
  have hd : 2 ≤ (3 : ℕ) := by decide
  have hbdd := StatMech.Sharpness.tildeBetaCIsingSet_bddAbove hd
  have hpos := StatMech.Sharpness.tildeBetaCIsing_pos hd
  exact StatMech.Sharpness.bc_eq_ising_of_sqrt_and_susceptibility (d := 3) (by decide)
    (fun β hβ => StatMech.Sharpness.sct_magnetization_meanfield_lower_bound_integrated 3 hbdd hpos hβ)

/-- The FK magnetization threshold used by the Atlas critical estimates agrees
with the comparator critical inverse temperature. -/
theorem criticalBeta_eq_atlas_isingFK_betaC :
    criticalBeta = StatMech.IsingFK.betaC (StatMech.Ising.magnetization 3) :=
  criticalBeta_eq_atlas_tildeBetaCIsing.trans
    (StatMech.FrontierA.isingFK_betaC_eq_tildeBetaCIsing (d := 3) (by decide)).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
