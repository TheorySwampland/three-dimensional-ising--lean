module

public import IsingI.Window.Bound
public import IsingI.Window.Deficit
public import IsingI.Bubble

/-! An estimate at real spacings using only lattice correlations.
All four test functions are fixed before the mesh is taken to zero. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter QFTModel.Ising3D QFTModel.Ising3D.StatisticalMechanics
open scoped Topology

theorem fourth_cumulant_gap_of_bubble (ν : CriticalState) (hb : UniformBubble ν)
    (f : Fin 4 → NormalizationTest) :
    ∃ c > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let Z := ∏ i, normalization ν (f i) a
      0 < Z ∧ c * Z ≤ -magnetizationFourthCumulant ν a f := by
  obtain ⟨d, hd, hD⟩ := Window.raw_gap ν hb f
  obtain ⟨C, hC, hZ⟩ := Window.standard_deviation_product ν f
  refine ⟨d / C, div_pos hd hC, ?_⟩
  filter_upwards [hD, hZ] with a h h'
  refine ⟨h'.1, (mul_le_mul_of_nonneg_left h'.2 (div_pos hd hC).le).trans ?_⟩
  rwa [← mul_assoc, div_mul_cancel₀ _ hC.ne']

/-- SM3. The constant can depend on the four tests, but is independent
of spacing on a whole punctured neighbourhood of zero. -/
theorem fourth_cumulant_gap (ν : CriticalState) (f : Fin 4 → NormalizationTest) :
    ∃ c > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let Z := ∏ i, normalization ν (f i) a
      0 < Z ∧ c * Z ≤ -magnetizationFourthCumulant ν a f :=
  fourth_cumulant_gap_of_bubble ν (uniformBubble ν) f

end IsingI
end
