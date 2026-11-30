module

public import NonzeroQFT.BalancedLowerSimonPlus
public import NonzeroQFT.TorusLowTemperatureActual

/-! The critical susceptibility has an absolute linear lower bound in the
comparator's unit nearest-neighbor model. -/

@[expose] public section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

theorem criticalBeta_pos : 0 < criticalBeta := by
  by_contra! h
  have hz : criticalBeta = 0 := le_antisymm h criticalBeta_nonneg
  have hm := one_le_simonBoxMass_critical_of_positive_plus_phase
    exists_positive_plusBoundaryMagnetization_of_dyadicTori 0
  norm_num [hz, simonBoxMass] at hm

theorem boxSusceptibility_linear_lower_critical (ν : CriticalState) (n : ℕ) :
    (n : ℝ) / 6 ≤ boxSusceptibility ν n :=
  boxSusceptibility_linear_lower_of_positive_plus_phase ν
    exists_positive_plusBoundaryMagnetization_of_dyadicTori n

end ConstructiveQFT.Model.Ising3D.ScalingLimit
