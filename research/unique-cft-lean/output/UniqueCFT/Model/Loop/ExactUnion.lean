module

public import UniqueCFT.Model.Loop.MixedPatch
public import UniqueCFT.Entropy.Curve.Dual
public import UniqueCFT.Entropy.Pulse.Platform

/-! Exact duality after shortening one of two added regions. Move the
complementary cut across the other arm, using only the finite charge
at the larger comparison region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.PulseWord.Algebra Entropy.Sweep Spectrum Set Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {A B D U V : Set ℂ}

theorem union_plane (ha : IsOpen A) (hu : IsOpen U) :
    (planeNet (completedGround hμ hR).net) (A ∪ U) = join ((planeNet (completedGround hμ hR).net) A) ((planeNet (completedGround hμ hR).net) U) :=
  curve_join hμ hR (ha.union hu) ha hu subset_union_left subset_union_right
    (by rw [Set.sdiff_self]; exact CurveCover.empty)

theorem rejoin_outside (hu : IsOpen U) (hd : Disjoint A U)
    (cu : CurveCover (frontier U)) (he : Curve.Exact (planeNet (completedGround hμ hR).net) A) :
    join ((planeNet (completedGround hμ hR).net) (closure (A ∪ U))ᶜ) ((planeNet (completedGround hμ hR).net) U) = ((planeNet (completedGround hμ hR).net) A).commutant := by
  have hh : closure A ⊆ Uᶜ := closure_minimal (disjoint_left.mp hd) hu.isClosed_compl
  have hi : U ⊆ (closure A)ᶜ := fun _ hz hw => hh hw hz
  have hx : (closure A)ᶜ \ closure U = (closure (A ∪ U))ᶜ := by
    rw [closure_union,compl_union,Set.sdiff_eq]
  rw [join_comm,←hx,←split_curve hμ hR isClosed_closure.isOpen_compl hu hi cu,
    ← he.eq (completed_local hμ hR),VonNeumannAlgebra.commutant_commutant]

theorem exact_union_of_frontier (hw : Curve.Windows B D U) (hv : IsOpen V)
    (hi : V ⊆ D) (cu : CurveCover (frontier U))
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ D)) (he' : Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ D ∪ U))
    (ht : Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ V)) (hf : Curve.charge (vacuum R) (planeNet (completedGround hμ hR).net) B D U ≠ ⊤) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ V ∪ U) := by
  rcases U.eq_empty_or_nonempty with h₀|hn
  · simpa only [h₀,union_empty] using ht
  have hm := completed_local hμ hR
  have hΩ := (vacuum_information R).unit
  have hd : Disjoint (B ∪ D) U := disjoint_union_left.mpr ⟨hw.base_right,hw.gap⟩
  have hk : B ∪ V ⊆ B ∪ D := union_subset_union Subset.rfl hi
  have hx : Apart ((planeNet (completedGround hμ hR).net) (closure (B ∪ V ∪ U))ᶜ) ((planeNet (completedGround hμ hR).net) U) :=
    hm.locality (disjoint_left.mpr fun _ hz hu => hz (subset_closure (.inr hu)))
  have hl : (planeNet (completedGround hμ hR).net) (closure (B ∪ D ∪ U))ᶜ ≤ (planeNet (completedGround hμ hR).net) (closure (B ∪ V ∪ U))ᶜ :=
    hm.isotone (compl_subset_compl.mpr (closure_mono (union_subset_union hk Subset.rfl)))
  have hp : (planeNet (completedGround hμ hR).net) (closure (B ∪ D ∪ U))ᶜ = cap ((planeNet (completedGround hμ hR).net) (B ∪ D)) ((planeNet (completedGround hμ hR).net) U) := by
    rw [cap,← union_plane hμ hR (hw.base.union hw.left) hw.right,
      ← he'.eq hm,VonNeumannAlgebra.commutant_commutant]
  have hc : Cyclic ((planeNet (completedGround hμ hR).net) (closure (B ∪ D ∪ U))ᶜ) (vacuum R) :=
    Notch.plane_cyclic (completedGround hμ hR) _ isClosed_closure.isOpen_compl
      (nonempty_compl.mpr (((hw.base_bound.union hw.left_bound).union hw.right_bound).isCompact_closure.ne_univ))
  have hu : Cyclic ((planeNet (completedGround hμ hR).net) U) (vacuum R) := Notch.plane_cyclic (completedGround hμ hR) _ hw.right hn
  have ht' := Curve.bounded_test (completedGround hμ hR) hm hw.right hw.right_bound
  have hf' : chargeAt (vacuum R) ((planeNet (completedGround hμ hR).net) (B ∪ V)) ((planeNet (completedGround hμ hR).net) (B ∪ D)) ((planeNet (completedGround hμ hR).net) U) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hf
    rw [Curve.charge,← union_plane hμ hR hw.base hw.left]
    exact chargeAt_le_of_interval hΩ (hm.isotone subset_union_left) le_rfl
      (hm.locality (hd.mono_left hk)) (hm.locality hd)
  have hh := spatial_expand hΩ hl hx hc hu ht' (hm.locality hd) hp
    (rejoin_outside hμ hR hw.right hd cu he)
    (rejoin_outside hμ hR hw.right (hd.mono_left hk) cu ht) hf'
  unfold Curve.Exact
  rw [hh,cap,VonNeumannAlgebra.commutant_commutant,←union_plane hμ hR (hw.base.union hv) hw.right]

theorem exact_union (hw : Curve.Windows B D U) (hv : IsOpen V)
    (hi : V ⊆ D) (_cb : CurveCover (frontier B)) (_cd : CurveCover (frontier D))
    (cu : CurveCover (frontier U)) (_cv : CurveCover (frontier V))
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ D)) (he' : Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ D ∪ U))
    (ht : Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ V)) (hf : Curve.charge (vacuum R) (planeNet (completedGround hμ hR).net) B D U ≠ ⊤) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (B ∪ V ∪ U) :=
  exact_union_of_frontier hμ hR hw hv hi cu he he' ht hf

end UniqueCFT.GNS
end
