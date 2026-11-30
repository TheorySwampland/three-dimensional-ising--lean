module

public import NonzeroQFT.AtlasUpperCubeTransfer
public import NonzeroQFT.AtlasUpperCubePair
public import NonzeroQFT.TorusSubcriticalZero

/-! The quadratic susceptibility bound for the comparator's critical cubic Ising model. -/

public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- At every positive radius the unaveraged susceptibility in the centered cube grows
at most quadratically. The finite torus Green estimate is applied below criticality,
where the actual plus-boundary limit eliminates the zero mode. -/
theorem exists_boxSusceptibility_quadratic_upper (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → boxSusceptibility ν r ≤ C * (r : ℝ) ^ 2 := by
  by_cases hβ : 0 < criticalBeta
  · exact boxSusceptibility_le_quadratic_of_atlas_block ν hβ
      (fun _ hb n k hside _ hx => freeBoxPairKernel_le_isingTorusTwoPoint hb n k hside hx)
      (fun _ hb hsub _ hε => eventually_isingTorusFourierZero_lt_of_lt_criticalBeta hb.le hsub hε)
  · have hz : criticalBeta = 0 := le_antisymm (le_of_not_gt hβ) criticalBeta_nonneg
    refine ⟨1, zero_lt_one, fun r hr => ?_⟩
    rw [← freeBoxSusceptibility_critical_eq ν, hz, freeBoxSusceptibility_beta_zero, one_mul]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ r from hr))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
