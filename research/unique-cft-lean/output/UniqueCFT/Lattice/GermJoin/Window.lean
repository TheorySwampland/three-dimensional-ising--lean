module

public import UniqueCFT.Lattice.GermJoin.Event
public import UniqueCFT.Lattice.Planar.Cover
public import UniqueCFT.Entropy.Contact.SeamCover

/-! Geometric consequences of local generation for the actual family
of planar updates, independent of the choice of correction factors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Metric Set Coupling
open Narrow (CurveCover)
open QFTModel.Ising3D

variable {μ : FieldLaw} (D : Records μ)

theorem split_of_generation (h : LocallyGenerated μ) : D.system.Split := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    change JointEvents μ.toMeasure (localGerm univ) (localGerm i.coreᶜ) (localGerm i.core)
    have hu : CurveCover (frontier (univ : Set ℂ)) := by
      rw [frontier_univ]
      exact CurveCover.empty
    simpa only [sdiff_eq, univ_inter] using h.split hu i.core_cover
  · intro i j _
    have hj : CurveCover (frontier j.coreᶜ) := by
      rw [frontier_compl]
      exact j.core_cover
    change JointEvents μ.toMeasure (localGerm j.coreᶜ) (localGerm i.coreᶜ)
      (localGerm (i.core \ j.core))
    exact (h.split hj i.core_cover).mono (localGerm_mono fun _ hx => hx.2)
      (localGerm_mono fun _ hx => ⟨hx.2, hx.1⟩)

/-- Arbitrarily small allowed stages around each point off Γ
generate the entire window record of i. -/
theorem generate_of_fine (h : LocallyGenerated μ) {Γ : Set ℂ} (hΓ : CurveCover Γ)
    (i : Patch) (S : Set Patch) (hf : D.system.Fine (i.window \ Γ) S)
    (s : Set TemperedField) (hs : MeasurableSet[localGerm i.window] s) :
    ∃ t, MeasurableSet[⨆ j : ↥S, localGerm j.val.window] t ∧ s =ᵐ[μ.toMeasure] t := by
  let M : FieldRecord := ⟨⨆ j : ↥S, localGerm j.val.window, iSup_le fun _ => localGerm_le _⟩
  refine h.events M i.window_cover hΓ ?_ s hs
  intro z hz
  obtain ⟨d, hd, hf⟩ := hf z ⟨interior_subset hz.1, hz.2⟩
  obtain ⟨j, hj, hzj⟩ := Patch.covers_compact (A := ball z d) (K := {z}) isOpen_ball
    (nonempty_ball.mpr hd) (singleton_subset_iff.mpr (mem_ball_self hd)) isCompact_singleton
  have hm : j ∈ S := hf j hj
  have hw : z ∈ j.window := j.inside (hzj (mem_singleton z))
  obtain ⟨e, he, hw⟩ := Metric.mem_nhds_iff.mp (j.open_window.mem_nhds hw)
  exact ⟨e, he, (localGerm_mono hw).trans
    (le_iSup (fun k : ↥S => localGerm k.val.window) ⟨j, hm⟩)⟩

end UniqueCFT.Entropy.Planar.Records
end
