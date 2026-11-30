module

public import NonzeroQFT.RegularityDiskBasis
public import NonzeroQFT.RegularityDirection

/-! Joint analyticity and convergence at any configuration admitting a full basis
of directions with uniformly controlled holomorphic moment translations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set Metric OsterwalderSchraderAxiom
open scoped Topology

/-- A uniformly bounded family of mollified traces has an unsmeared extension
whose trace agrees with the density at every known point of convergence. -/
theorem exists_unsmeared_direction_section {n : ℕ} {μ : FieldLaw} (v y : Config 2 n)
    {U : Set (Config 2 n)} {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hlim : ∀ a ∈ U, Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ a r r.2) atBot
      (𝓝 (mollifiedDensity μ n a)))
    (H : ∀ {ε : ℝ} (he : 0 < ε), ε ≤ R → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z | -R < z.re} ∧ (∀ z, -R < z.re → ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, -R < t → G t = (mollifiedMoment μ (y + t • v) ε he : ℂ)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | -R < z.re} ∧
      (∀ z, -R < z.re → ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, -R < t → y + t • v ∈ U → G t = (mollifiedDensity μ n (y + t • v) : ℂ) := by
  exact exists_unsmeared_moment_section (D := {z | -R < z.re}) v y
    (isOpen_lt continuous_const Complex.continuous_re) hR hB hlim H

/-- A full basis of physical holomorphic translation directions suffices for
analyticity and for pointwise convergence through all positive smearing radii. -/
theorem IsProbeTangent.mollifiedDensity_of_direction_basis {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Config 2 n) (E : (ι → ℝ) ≃L[ℝ] Config 2 n)
    (hdir : ∀ i, HasLocalMomentDirection μ x (E (Pi.single i 1))) :
    AnalyticAt ℝ (mollifiedDensity μ n) x ∧
      Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ x r r.2) atBot
        (𝓝 (mollifiedDensity μ n x)) :=
  ht.mollifiedDensity_of_disk_direction_basis x E (fun i => (hdir i).disk)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
