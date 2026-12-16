module

public import UniqueCFT.Entropy.Curve.Probe
public import UniqueCFT.Lattice.PlanePinConvergence

/-! Passing probe monotonicity to the infinite plane. The data
processing argument is performed before taking the box limit, where
the complement of a promoted record is an actual finite subsystem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Finset Filter
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable (ν : CriticalState) {P B Q C T V X : Finset Site}

theorem increment_box (P B Q C X : Finset Site) :
    Tendsto (fun n => siteIncrement (Pinned.profile (planeBoxLaw n) (planeBox n)) P B Q C X)
      atTop (𝓝 (siteIncrement (Pinned.regionProfile (planeLaw ν)) P B Q C X)) :=
  ((tendsto_planeProfile ν _ _).sub (tendsto_planeProfile ν _ _)).sub
    ((tendsto_planeProfile ν _ _).sub (tendsto_planeProfile ν _ _))

theorem plane_extend_probe (B P : Finset Site) (hi : X ⊆ V) (hd : Disjoint T V) :
    siteIncrement (Pinned.regionProfile (planeLaw ν)) P B P (B ∪ T) X ≤
      siteIncrement (Pinned.regionProfile (planeLaw ν)) P B P (B ∪ T) V := by
  apply le_of_tendsto_of_tendsto (increment_box ν _ _ _ _ _) (increment_box ν _ _ _ _ _)
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop P)] with n hn
  exact extend_probe (Pinned.law _ _) hn hi hd

theorem plane_record_probe (hd : Disjoint P T) (he : Disjoint (P ∪ T) (B ∪ V))
    (hi : X ⊆ V) :
    siteIncrement (Pinned.regionProfile (planeLaw ν)) P B (P ∪ T) B X ≤
      siteIncrement (Pinned.regionProfile (planeLaw ν)) P B (P ∪ T) B V := by
  apply le_of_tendsto_of_tendsto (increment_box ν _ _ _ _ _) (increment_box ν _ _ _ _ _)
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop P),
    tendsto_planeBox.eventually (eventually_ge_atTop T),
    tendsto_planeBox.eventually (eventually_ge_atTop (B ∪ V))] with n hp ht hb
  exact record_probe (Pinned.law _ _) hp (subset_sdiff.mpr ⟨ht,hd.symm⟩)
    (subset_sdiff.mpr ⟨hb,he.symm⟩) hi

theorem plane_promote_probe (hd : Disjoint P T) (he : Disjoint (P ∪ T) (B ∪ V))
    (hi : X ⊆ V) :
    siteIncrement (Pinned.regionProfile (planeLaw ν)) (P ∪ T) B P (B ∪ T) X ≤
      siteIncrement (Pinned.regionProfile (planeLaw ν)) (P ∪ T) B P (B ∪ T) V := by
  apply le_of_tendsto_of_tendsto (increment_box ν _ _ _ _ _) (increment_box ν _ _ _ _ _)
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop P),
    tendsto_planeBox.eventually (eventually_ge_atTop T),
    tendsto_planeBox.eventually (eventually_ge_atTop (B ∪ V))] with n hp ht hb
  exact promote_probe (Pinned.law _ _) hp (subset_sdiff.mpr ⟨ht,hd.symm⟩)
    (subset_sdiff.mpr ⟨hb,he.symm⟩) hi

end UniqueCFT.Entropy.Sweep.Curve
end
