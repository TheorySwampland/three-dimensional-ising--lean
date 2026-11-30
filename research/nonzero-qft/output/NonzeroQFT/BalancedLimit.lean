module

public import NonzeroQFT.BalancedContact
public import NonzeroQFT.BalancedLowerPointwise
public import NonzeroQFT.BalancedInfraredOS
public import NonzeroQFT.BalancedRotation

/-! Proposition A from absolute one-scale susceptibility bounds. The lattice
scales are selected with square-root past control and quadratic future control,
and those same bounds persist through extraction of the actual field limit. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter

/-- A linear lower bound and a quadratic upper bound on the critical box
susceptibility suffice for the nonzero continuum limit of the given critical state. -/
theorem CriticalState.exists_qftTangent_of_boxSusceptibility_bounds (ν : CriticalState)
    (hlower : ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, c * (n : ℝ) ≤ boxSusceptibility ν n)
    (hupper : ∃ C : ℝ, ∀ n : ℕ, 0 < n → boxSusceptibility ν n ≤ C * (n : ℝ)^2) :
    ∃ μ : FieldLaw, IsQFTTangent ν μ := by
  obtain ⟨N,μ,M,l,hl,hle,hN,hp,hbal,ht,hm,hpair,hconv,hrep,hno⟩ :=
    ν.exists_balanced_jointLimit hlower hupper
  let : l.NeBot := hl
  have hfuture : FutureSusceptibilitySquaredRatio ν N := fun j => (hbal j).future
  have hd := hconv.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht
  have hg := ht.angularGrowth_of_pointwiseDecay hN hp (hfuture.selectedPointwiseDecay hN.tendsto_atTop)
  have hsep : SeparatedRotationInvariant M := hg.rotation_invariant_on_separated_tests hd hconv ht.1.1
  exact ⟨μ, ht.isQFTTangent_of_futureSquaredRatio_and_rotation hN.tendsto_atTop hp hm hpair hfuture
    (hsep.properRotationMoments hno hrep)⟩

/-- The classical three-dimensional one-scale bounds, inverse square below and
inverse radius above, imply Proposition A. They need only hold at the critical
free state used to form the tangent. -/
theorem CriticalState.exists_qftTangent_of_twoPoint_powerBounds (ν : CriticalState)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hpower : ∀ x : Site, x ≠ 0 → c / (latticeRadius x : ℝ)^2 ≤ spinCorrelation ν x ∧
      spinCorrelation ν x ≤ C / (latticeRadius x : ℝ)) :
    ∃ μ : FieldLaw, IsQFTTangent ν μ := by
  apply ν.exists_qftTangent_of_boxSusceptibility_bounds
  · exact ⟨24*c, by positivity, 0, fun n _ =>
      boxSusceptibility_linear_of_inverse_square_radius ν hc.le (fun x hx => (hpower x hx).1) n⟩
  · exact ⟨1+26*C, boxSusceptibility_quadratic_of_inverse_radius ν hC (fun x hx => (hpower x hx).2)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
