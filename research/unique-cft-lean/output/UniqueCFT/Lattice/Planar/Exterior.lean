module

public import UniqueCFT.Lattice.GermJoin.Split

/-! Readings of a possibly unbounded record belong to the algebra of
any open set containing its interior if the boundary is removable.
In particular this applies to the whole exterior of a patch core. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Metric Set Coupling
open Narrow (CurveCover)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) {U V A : Set ℂ}

theorem readings_of_interior (h : LocallyGenerated μ) (hc : CurveCover (frontier U))
    (ho : IsOpen V) (hi : interior U ⊆ V) :
    readings globalGerm (localGerm U) μ.toMeasure ⊆ D.net V := by
  let I := {j : Patch // closure j.window ⊆ V}
  let M : FieldRecord := ⟨⨆ j : I, localGerm j.val.window, iSup_le fun _ => localGerm_le _⟩
  suffices hloc : ∀ z ∈ interior U \ frontier U,
      ∃ d : ℝ, 0 < d ∧ localGerm (ball z d) ≤ M.val by
    intro x hx
    exact readings_mem_of_generation (R := fun j : I => localGerm j.val.window)
      (localGerm_le_globalGerm U) (fun _ => localGerm_le_globalGerm _)
      (h.events M hc hc hloc)
      (fun j _ hm => D.system.reading_mem (i := j.val) j.property hm) x hx
  intro z hz
  have hm := hi hz.1
  obtain ⟨j,hj,hzj⟩ := Patch.covers_compact (K := {z}) ho ⟨z,hm⟩
    (singleton_subset_iff.mpr hm) isCompact_singleton
  obtain ⟨d,hd,hw⟩ := Metric.mem_nhds_iff.mp
    (j.open_window.mem_nhds (j.inside (hzj (mem_singleton z))))
  exact ⟨d,hd,(localGerm_mono hw).trans
    (le_iSup (fun k : I => localGerm k.val.window) ⟨j,hj⟩)⟩

theorem exterior (hμ : IsSubsequentialScalingLimit ν p a μ) (u : Patch)
    (hA : closure A ⊆ u.core) :
    readings globalGerm (localGerm u.coreᶜ) μ.toMeasure ⊆ D.net (closure A)ᶜ := by
  apply D.readings_of_interior (locallyGenerated (ν := ν) hμ)
    _ isClosed_closure.isOpen_compl (interior_subset.trans (compl_subset_compl.mpr hA))
  rw [frontier_compl]
  exact u.core_cover

end UniqueCFT.Entropy.Planar.Records
end
