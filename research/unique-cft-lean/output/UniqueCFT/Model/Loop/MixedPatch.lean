module

public import UniqueCFT.Model.Loop.MixedJoin
public import UniqueCFT.Conformal.Strict.Result
public import UniqueCFT.Conformal.FiniteChain.GNS

/-! A finite local information cost propagates relative closure from
a local mixed partition to the whole plane. Duality of the enlarged
partition then gives duality before the patch was added. An empty
move needs neither a local chart nor a finite cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)
    {U W V U' V' E : Set ℂ}

def LocalPatch (U W E : Set ℂ) : Prop :=
  E.Nonempty → Bornology.IsBounded E ∧ ∃ B P D : Set ℂ,
    PlanePartition B P D ∧ B ⊆ U ∧ P ⊆ W ∧ E ⊆ D ∧ B.Nonempty ∧
    mixed hμ hR B P = (mixed hμ hR D P).commutant ∧
    chargeAt (vacuum R) (mixed hμ hR B P) (mixed hμ hR U W)
      (planeNet (completedGround hμ hR).net E) ≠ ⊤

theorem mixed_closed_patch (h : PlanePartition U W V) (ho : IsOpen E) (hi : E ⊆ V)
    (hc : Narrow.CurveCover (frontier E)) (hp : LocalPatch hμ hR U W E) :
    ClosedOver (mixed hμ hR U W) (planeNet (completedGround hμ hR).net E) := by
  have hm := completed_local hμ hR
  have ha : Apart (mixed hμ hR U W) (planeNet (completedGround hμ hR).net E) :=
    (mixed_local hμ hR h).mono le_rfl ((hm.isotone hi).trans (le_join_left _ _))
  rcases E.eq_empty_or_nonempty with he|hn
  · subst E
    refine le_antisymm ?_ (le_meet.mpr ⟨le_join_left _ _,ha⟩)
    exact (le_meet.mp le_rfl).1.trans (PulseWord.Algebra.join_le.mpr
      ⟨le_rfl,plane_empty_le hμ hR _⟩)
  obtain ⟨hb,B,P,D,hd,hb',hp',he,hn',hl,hf⟩ := hp hn
  have hv := vacuum_information R
  exact (mixed_removable hμ hR hd hl hn' ho hn he hc).closed hv
    (spatialRepresents hv.unit) (mixed_le_mixed hμ hR hb' hp') ha
    (Sweep.Curve.bounded_test (completedGround hμ hR) hm ho hb) hf

theorem mixed_patch (h : PlanePartition U W V) (h' : PlanePartition U' W V')
    (hu : U ⊆ U') (hv : V' ⊆ V) (hp : LocalPatch hμ hR U W (V ∩ U'))
    (hd : mixed hμ hR U' W = (mixed hμ hR V' W).commutant) :
    mixed hμ hR U W = (mixed hμ hR V W).commutant := by
  have hc : Narrow.CurveCover (frontier (V ∩ U')) :=
    (h.right_curve.union h'.left_curve).mono ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))
  have ht := mixed_closed_patch hμ hR h (h.right.inter h'.left) inter_subset_left hc hp
  rw [mixed_loss hμ hR h h' hv]
  exact Gain.recover ht ((mixed_gain hμ hR h h' hu).symm.trans hd)

end UniqueCFT.GNS
end
