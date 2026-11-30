module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField

/-! Translation from probe normalization to positive field units. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- A positive reflected pairing of the limiting law forces the probe normalization to be
positive on the tail of a mesh with converging probe moments. -/
theorem ProbeMomentsConverge.eventually_normalization_pos
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (hm : ProbeMomentsConverge ν p a μ)
    (hpair : HasPositiveReflectedPairing μ) :
    ∀ᶠ j in atTop, 0 < normalization ν p (a j) := by
  obtain ⟨f, _, _, hpositive⟩ := hpair
  let tests : Fin 2 → RealTest := ![reflectTest f, f]
  have hμ : 0 < mixedMoment μ tests := by
    simpa [mixedMoment, tests, Fin.prod_univ_two] using hpositive
  have hlimit := (hm 2 tests).2.2
  filter_upwards [hlimit.eventually_const_lt hμ] with j hj
  have hnonneg : 0 ≤ normalization ν p (a j) := Real.sqrt_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro hz
  have hzeroField : normalizedMagnetization ν p (a j) = fun _ => 0 := by
    funext σ
    simp [normalizedMagnetization, ← hz]
  have hdirac : (probeFieldLaw ν p (a j)).toMeasure = Measure.dirac (0 : TemperedField) := by
    simp [probeFieldLaw, hzeroField, Measure.map_const]
  have hzero : mixedMoment (probeFieldLaw ν p (a j)) tests = 0 := by
    simp [mixedMoment, hdirac, Fin.prod_univ_two]
  exact (lt_irrefl 0) (hzero ▸ hj)

/-- A probe tangent with converging moments and a positive reflected pairing gives a
field limit in positive units on the same mesh once the lattice field exists there. -/
theorem IsProbeTangent.exists_isFieldLimit {ν : CriticalState} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (ht : IsProbeTangent ν p a μ)
    (hm : ProbeMomentsConverge ν p a μ)
    (hmesh : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j))
    (hpair : HasPositiveReflectedPairing μ) :
    ∃ z : ℝ → FieldUnit, IsFieldLimit ν atTop a z μ := by
  have hpos := hm.eventually_normalization_pos hpair
  let z : ℝ → FieldUnit := fun t =>
    if h : 0 < normalization ν p t then ⟨(normalization ν p t)⁻¹, inv_pos.mpr h⟩
    else ⟨1, one_pos⟩
  have hlaw : (fun j => rescaledFieldLaw ν (a j) (z (a j))) =ᶠ[atTop]
      fun j => probeFieldLaw ν p (a j) := by
    filter_upwards [hpos] with j hj
    simp only [rescaledFieldLaw, probeFieldLaw, z, dite_eq_left hj]
    rfl
  refine ⟨z, ⟨hmesh, ht.2.congr' hlaw.symm⟩, ?_⟩
  intro n f
  obtain ⟨hμ, hcutoff, hlimit⟩ := hm n f
  refine ⟨hμ, ?_, hlimit.congr' ?_⟩
  · filter_upwards [hlaw] with j hj
    rw [hj]
    exact hcutoff j
  · filter_upwards [hlaw] with j hj
    rw [hj]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
