module

public import UniqueCFT.Lattice.Transfer.Half
public import UniqueCFT.Lattice.Transfer.Germ
public import UniqueCFT.Lattice.Transfer.Radial
import IsingI.Auxiliary

/-!
# Every bounded plane germ on the same realization

For an arbitrary variance-normalized subsequential law, all windows
and all bounded regions use the same coupling. No additional convergence
or regularity assumptions on the magnetic field are required.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Bornology Entropy Entropy.Kosaki Narrow.Germ
open Narrow (CurveCover)
open Coupling (planeLift localGerm localField localField_le localField_mono germNeighborhood)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U V Γ : Set ℂ} {S A B : ℕ → Finset Site}

def germSpace (μ : FieldLaw) (U : Set ℂ) :=
  lpMeas ℝ ℝ (localGerm U) 2 μ.toMeasure

instance (μ : FieldLaw) (U : Set ℂ) : CompleteSpace (germSpace μ U) := by
  have : Fact (localGerm U ≤ (inferInstance : MeasurableSpace TemperedField)) :=
    ⟨Coupling.localGerm_le U⟩
  unfold germSpace
  infer_instance

namespace Realization

variable (r : Realization ν p a μ)

/-- Strong convergence of the microscopic prediction operator on
every moving bulk vector. Boundary spins are optional. -/
theorem germ_limit (hU : IsBounded U) (hc : IsClosed U)
    (hΓ : CurveCover Γ) (hi : frontier U ⊆ Γ) (ho : Γ ⊆ U)
    (hs : Tracks a U Γ S) :
    GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (S n)) := by
  have := field_separable μ
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ r.limit
  let N := fun j => lpMeas ℝ ℝ (localField (germNeighborhood U j)) 2 μ.toMeasure
  have hN (j : ℕ) : (N j).HasOrthogonalProjection := by
    have : Fact (localField (germNeighborhood U j) ≤
      (inferInstance : MeasurableSpace TemperedField)) := ⟨localField_le _⟩
    unfold N
    infer_instance
  have he : (⨅ j, N j) = germSpace μ U := by
    rw [germSpace, Coupling.localGerm_eq hU, Coupling.lp_planeGerm]
  intro u x hu
  refine hs.germ_limit (B := germSpace μ U) (N := N) r.limit hK r.measure hU hc hΓ hi ho
    (fun _ hd _ hb => r.sides hd hb) he.le ?_ (r.dense_remote U) hu
  intro j
  refine ⟨Coupling.germWidth j, (localField (germNeighborhood U j)).comap Prod.fst, Coupling.germWidth_pos j, ?_,
    r.windows (germNeighborhood U j), ?_⟩
  · exact (MeasurableSpace.comap_mono (localField_le _)).trans
      (Coupling.limit_law μ).measurable.comap_le
  intro W hv hb
  exact bounded_lpMeas_pullback (Coupling.limit_law μ) (localField_le _) zero_le_one hv hb

theorem sensors (g : RadialGap a A B) :
    ∃ c : CubicSeparation A B,
      (∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν r.spin (Coupling.law μ) Prod.fst A c.wall ε)) ∧
      (∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν r.spin (Coupling.law μ) Prod.fst B c.wall ε)) := by
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ r.limit
  have hw := r.windows Set.univ
  rw [Coupling.localField_univ] at hw
  exact g.sensors r.limit hK hw

/-- One simultaneous extraction can then be used for both the joint
and independent endpoint densities. -/
theorem tests_vanish (g : RadialGap a A B)
    (hA : GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (A n)))
    (hB : GermLimit (bulkMap μ) (germSpace μ V) (fun n => spinSpace (r.measure n) (B n))) :
    ∃ (s : ℕ → ℕ) (c : CubicSeparation (A ∘ s) (B ∘ s)), StrictMono s ∧
      TestsVanish c (Copies.product fun n => r.measure (s n)) := by
  have := field_separable μ
  obtain ⟨c, ha, hb⟩ := r.sensors g
  have hu : (lpMeas ℝ ℝ (localGerm U) 2 μ.toMeasure).HasOrthogonalProjection :=
    inferInstanceAs (germSpace μ U).HasOrthogonalProjection
  have hv : (lpMeas ℝ ℝ (localGerm V) 2 μ.toMeasure).HasOrthogonalProjection :=
    inferInstanceAs (germSpace μ V).HasOrthogonalProjection
  obtain ⟨s, hs, ht⟩ := tests_of_germs (Coupling.localGerm_le U) (Coupling.localGerm_le V)
    (Coupling.limit_law μ) r.measure c hA hB ha hb
  exact ⟨s, c.comp hs.tendsto_atTop, hs, ht⟩

end Realization
end UniqueCFT.Transfer
end
