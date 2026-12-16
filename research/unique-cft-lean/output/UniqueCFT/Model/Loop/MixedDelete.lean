module

public import UniqueCFT.Model.Loop.MixedRecord
public import UniqueCFT.Entropy.Pulse.RemovalQuantum
public import UniqueCFT.Lattice.Planar.Mixed.Puncture

/-! A finite conditional measurement permits deletion of a remote
part of the common record while preserving exact mixed duality.
No regularity assumption on the new cut beyond a rectifiable frontier
is needed, and no duality for the reduced record enters its own proof. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {A P L E : Set ℂ}

theorem diagonal_cut (hp : IsOpen P) (hl : IsOpen L)
    (cp : CurveCover (frontier P)) (cl : CurveCover (frontier L)) :
    diagonal hμ hR P ≤ join (diagonal hμ hR L)
      (planeNet (completedGround hμ hR).net (P \ closure L)) := by
  have he := hp.sdiff (isClosed_closure (s := L))
  have ce := cp.frontier_diff (cl.mono frontier_closure_subset)
  have hs : diagonal hμ hR P ≤ diagonal hμ hR (L ∪ (P \ closure L)) := by
    unfold diagonal
    apply represent_mono
    apply diagonal_le_of_curve hμ cp cl
    rw [(hl.union he).interior_eq]
    rintro z ⟨hz,hn⟩
    by_cases hm : z ∈ L
    · exact .inl hm
    exact .inr ⟨interior_subset hz,fun hc => hn ⟨hc,fun hi => hm (interior_subset hi)⟩⟩
  rw [diagonal_union hμ hR hl he cl ce] at hs
  exact hs.trans (join_mono le_rfl (diagonal_le hμ hR he ce))

theorem mixed_closed_record (ha : IsOpen A) (hn : A.Nonempty)
    (hl : IsOpen L) (cl : CurveCover (frontier L)) (he : IsOpen E)
    (ce : CurveCover (frontier E)) (hb : Bornology.IsBounded E) (hi : E ⊆ (closure L)ᶜ)
    (hd : Disjoint A E) (hf : chargeAt (vacuum R) (diagonal hμ hR L) (mixed hμ hR A L)
      (planeNet (completedGround hμ hR).net E) ≠ ⊤) :
    ClosedOver (mixed hμ hR A L) (planeNet (completedGround hμ hR).net E) := by
  let M := planeNet (completedGround hμ hR).net
  have h := completed_local hμ hR
  have hp : Apart (diagonal hμ hR L) (M E) :=
    (h.locality (disjoint_left.mpr (fun _ hp he => hi he (subset_closure hp)) :
      Disjoint L E)).mono (diagonal_le hμ hR hl cl) le_rfl
  have hm : Apart (mixed hμ hR A L) (M E) := (h.locality hd).join_left hp
  rcases E.eq_empty_or_nonempty with h₀|h₀
  · subst E
    exact le_antisymm ((le_meet.mp le_rfl).1.trans (PulseWord.Algebra.join_le.mpr
      ⟨le_rfl,plane_empty_le hμ hR _⟩)) (le_meet.mpr ⟨le_join_left _ _,hm⟩)
  have hv := vacuum_information R
  have h₁ : Cyclic (M A) (vacuum R) := Notch.plane_cyclic (completedGround hμ hR) _ ha hn
  have h₂ : Cyclic (M E) (vacuum R) := Notch.plane_cyclic (completedGround hμ hR) _ he h₀
  exact (diagonal_closed hμ hR hl cl he ce hi).propagate hv (spatialRepresents hv.unit)
    (le_join_right _ _) hm (h₁.mono (le_join_left _ _)) h₂
    (Sweep.Curve.bounded_test (completedGround hμ hR) h he hb) hf

theorem mixedExact_shrink (ha : IsOpen A) (hp : IsOpen P) (hl : IsOpen L)
    (ca : CurveCover (frontier A)) (cp : CurveCover (frontier P)) (cl : CurveCover (frontier L))
    (hd : Disjoint A P) (hi : L ⊆ P) (hb : Bornology.IsBounded P)
    (he : Sweep.Curve.MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR) A P)
    (hf : chargeAt (vacuum R) (diagonal hμ hR L) (mixed hμ hR A L)
      (planeNet (completedGround hμ hR).net (P \ closure L)) ≠ ⊤) :
    Sweep.Curve.MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR) A L := by
  rcases A.eq_empty_or_nonempty with h₀|h₀
  · subst A
    exact mixedExact_empty hμ hR hl cl
  let M := planeNet (completedGround hμ hR).net
  let E := P \ closure L
  let V := (closure (A ∪ P))ᶜ
  let V' := (closure (A ∪ L))ᶜ
  have h := PlanePartition.standard ha hp ca cp hd
  have h' := PlanePartition.standard ha hl ca cl (hd.mono_right hi)
  have hV : V ⊆ V' := compl_subset_compl.mpr (closure_mono (union_subset_union Subset.rfl hi))
  have hj : E ⊆ V' := by
    have hsub : closure A ⊆ Pᶜ := closure_minimal (disjoint_left.mp hd) hp.isClosed_compl
    rw [show V' = (closure (A ∪ L))ᶜ from rfl,closure_union]
    exact fun _ hz hu => hu.elim (fun ha => hsub ha hz.1) hz.2
  have hI : M E ≤ mixed hμ hR V' L :=
    ((completed_local hμ hR).isotone hj).trans (le_join_left _ _)
  have hQ : (mixed hμ hR V' L).commutant ≤ mixed hμ hR A P :=
    (anti (mixed_mono_partition hμ hR h.swap h'.swap hV Subset.rfl)).trans he
  have hJ : mixed hμ hR A P ≤ join (mixed hμ hR A L) (M E) := by
    unfold mixed
    rw [join_assoc]
    exact join_mono le_rfl (diagonal_cut hμ hR hp hl cp cl)
  have hc := mixed_closed_record hμ hR ha h₀ hl cl (hp.sdiff isClosed_closure)
    (cp.frontier_diff (cl.mono frontier_closure_subset)) (hb.subset sdiff_subset)
    (fun _ hz => hz.2) (hd.mono_right sdiff_subset) hf
  exact (le_meet.mpr ⟨hQ.trans hJ,anti hI⟩).trans_eq hc

end UniqueCFT.GNS
end
