module

public import UniqueCFT.Model.Loop.PromoteDual

/-! Promoting a read to a quantum measurement costs the decrease of
its information with the exterior. The chain is used before taking
any difference of continuum quantities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra
open GNS.Spectrum Set Filter Real
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P B T V : Set ℂ}

namespace GNS

theorem promote_charge (hw : RecordedWindows P B T V)
    (he₁ : exactRecorded hμ hR B (P ∪ T)) (he₂ : exactRecorded hμ hR (B ∪ T) P)
    (he₃ : exactRecorded hμ hR (B ∪ V) (P ∪ T)) (he₄ : exactRecorded hμ hR (B ∪ T ∪ V) P) :
    chargeAt (vacuum R) (diagonal hμ hR P) (join (diagonal hμ hR P) (diagonal hμ hR T))
        (planeNet (completedGround hμ hR).net (closure (P ∪ T ∪ B))ᶜ) =
      chargeAt (vacuum R) (diagonal hμ hR P) (join (diagonal hμ hR P) (diagonal hμ hR T))
        (planeNet (completedGround hμ hR).net (closure (P ∪ T ∪ (B ∪ V)))ᶜ) +
      chargeAt (vacuum R) (mixed hμ hR B (P ∪ T)) (mixed hμ hR (B ∪ T) P)
        (planeNet (completedGround hμ hR).net V) := by
  let M := planeNet (completedGround hμ hR).net
  let E := (closure (P ∪ T ∪ B ∪ V))ᶜ
  have v := vacuum_information R
  have hm := completed_local hμ hR
  have hp := hw.prior.union hw.left
  have hpv : Disjoint (P ∪ T) V := disjoint_union_left.mpr ⟨hw.prior_right,hw.gap⟩
  have h₀ : Disjoint (P ∪ T ∪ B) V := disjoint_union_left.mpr ⟨hpv,hw.base_right⟩
  have he : Disjoint (P ∪ T) E :=
    disjoint_left.mpr fun _ hz hh => hh (subset_closure (.inl (.inl hz)))
  have hev : Disjoint E V := disjoint_left.mpr fun _ hz hh => hz (subset_closure (.inr hh))
  obtain ⟨h₁,h₁'⟩ := promote_cap hμ hR hp hw.base hw.right
    (hw.left_prior.symm.mono_left subset_union_left) hpv hw.base_right he₁ he₃
  obtain ⟨h₂,h₂'⟩ := promote_cap hμ hR hw.prior (hw.base.union hw.left) hw.right
    (hw.disjoint.symm.mono_left subset_union_left) hw.prior_right hw.right_free he₂ he₄
  have ht : chargeAt (vacuum R)
      (cap (mixed hμ hR (B ∪ T) P) (M V)) (cap (mixed hμ hR B (P ∪ T)) (M V)) (M V) =
      chargeAt (vacuum R) (mixed hμ hR B (P ∪ T)) (mixed hμ hR (B ∪ T) P) (M V) :=
    Gain.Dual.eq v.dual (mixed_promote hμ hR hw.prior hw.base.isOpen hw.left)
      (mixed_apart_probe hμ hR hw.prior hw.right_free hw.prior_right)
      (bounded_test (completedGround hμ hR) hm hw.right.isOpen hw.right.bounded) h₁ h₂
  have hv : Approximable (M E) :=
    exterior_approximable hm (Entropy.Isolated.planeNet_openLimit _) isClosed_closure.isOpen_compl
  have hi : diagonal hμ hR P ≤ diagonal hμ hR (P ∪ T) :=
    Planar.represent_mono _ (Planar.diagonal_mono μ subset_union_left)
  have hj := diagonal_le hμ hR hp.isOpen hp.curve
  have hs := v.recovery.split v.unit v.finite (adjoins _) hi
    ((hm.locality he).mono hj le_rfl) ((hm.locality hpv).mono hj le_rfl)
    (hm.locality hev) hv (hm.matrix _ hw.right.isOpen hw.right.bounded)
  rw [← diagonal_union hμ hR hw.prior.isOpen hw.left.isOpen hw.prior.curve hw.left.curve,
    ← union_assoc (P ∪ T) B V,mixed_outer_split hμ hR (hp.union hw.base) hw.right h₀,
    ← ht]
  unfold M at *
  rw [h₁',h₂',show B ∪ (P ∪ T) = P ∪ T ∪ B by ac_rfl,
    show B ∪ T ∪ P = P ∪ T ∪ B by ac_rfl,mixed,mixed,
    join_comm _ (diagonal hμ hR P),join_comm _ (diagonal hμ hR (P ∪ T))]
  exact hs

end GNS

namespace FixedArmLimit

theorem promote_transfer (h : FixedArmLimit hμ hR α t) (hw : RecordedWindows P B T V)
    (hs : Disjoint (closure T) (closure (closure (P ∪ T ∪ B))ᶜ))
    (he₁ : GNS.exactRecorded hμ hR B (P ∪ T)) (he₂ : GNS.exactRecorded hμ hR (B ∪ T) P)
    (he₃ : GNS.exactRecorded hμ hR (B ∪ V) (P ∪ T))
    (he₄ : GNS.exactRecorded hμ hR (B ∪ T ∪ V) P) :
    GNS.incrementTransfer hμ hR t (P ∪ T) B P (B ∪ T) V := by
  have hd := disjoint_union_right.mpr ⟨hw.prior_left,hw.prior_base⟩
  have hd' := disjoint_union_right.mpr ⟨hw.prior_left,
    disjoint_union_right.mpr ⟨hw.prior_base,hw.prior_right⟩⟩
  have hg := disjoint_union_right.mpr ⟨hw.base_left.symm,hw.gap⟩
  have hs' := hs.mono_right (closure_mono (compl_subset_compl.mpr (closure_mono
    (union_subset_union (Subset.rfl (s := P ∪ T)) (subset_union_left (t := V))))))
  have he₄' : GNS.exactRecorded hμ hR (B ∪ V ∪ T) P := by rwa [union_right_comm]
  have h₁ := h.exterior_transfer_of_exact hw.prior hw.base hw.left hd hw.base_left.symm hs he₂
  have h₂ := h.exterior_transfer_of_exact hw.prior (hw.base.union hw.right) hw.left hd' hg hs' he₄'
  have ht := h₁.diff h₂ (GNS.promote_charge hw he₁ he₂ he₃ he₄)
  exact ht.congr (.of_forall fun n => exteriorRead_sub _ _ _ _ _ _) rfl

end FixedArmLimit
end UniqueCFT
end
