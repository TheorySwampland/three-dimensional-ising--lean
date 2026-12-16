module

public import UniqueCFT.Lattice.Planar.Mixed.Action
public import UniqueCFT.Lattice.ContactTransfer.Margin
public import UniqueCFT.Lattice.Strip.Window.Single.Recovery

/-! Simultaneous rotation of the two measured and two unmeasured
regions. Strict interior coverage suffices at every further extraction
of the physical mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Planar PulseWord.Algebra ContactTransfer Filter Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling (globalGerm)
open Narrow (CurveCover)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {S : ℕ → Finset PlaneSite} {U W V Y : Set ℂ} {θ : Circle}

theorem single_contains {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (r : UniqueCFT.Transfer.Realization ν p (a ∘ k) μ)
    (h : ContainsInterior a S θ U) :
    Single.Contains r (S ∘ k) (rotation θ ⁻¹' U) := by
  intro u hu
  have hc := (u.bounded.isCompact_closure.image (rotation θ).continuous).isClosed
  have hi := h (rotation θ '' closure u.window) (by
    rw [hc.closure_eq]
    exact image_subset_iff.mpr hu)
  exact (hi.comp hk).interior r.limit.1 u
    (fun z hz => mem_image_of_mem _ (subset_closure hz))

theorem rotated_curve (θ : Circle) (hc : CurveCover (frontier W)) :
    CurveCover (frontier (rotation θ ⁻¹' W)) :=
  Planar.Patch.cover_preimage (f := (rotation θ).toHomeomorph)
    (rotation θ).symm.isometry.lipschitzWith hc

theorem mixed_resolvent (hμ : IsSubsequentialScalingLimit ν p a μ)
    (D : Records μ) (θ : Circle) (U W V Y : Set ℂ) {t : ℝ} (ht : 0 < t) :
    resolvent (vacuum globalGerm μ.toMeasure) (D.mixed (rotation θ ⁻¹' U) (rotation θ ⁻¹' W))
      (D.mixed (rotation θ ⁻¹' V) (rotation θ ⁻¹' Y)) t =
        resolvent (vacuum globalGerm μ.toMeasure) (D.mixed U W) (D.mixed V Y) t := by
  have hm : D.MixedAction (rotation θ) := by
    simpa only [sub_zero] using D.mixedAction_rigid (ν := ν) hμ θ 0
  obtain ⟨w,hw,he⟩ := hm.mixed
  have hh := resolvent_conjugate w (norm_vacuum globalGerm μ.toMeasure)
    (D.mixed U W) (D.mixed V Y) ht
  rw [hw] at hh
  rw [he,he]
  exact hh

end UniqueCFT.StripWindow.Mixed
end
