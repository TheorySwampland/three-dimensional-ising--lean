module

public import UniqueCFT.Model.Loop.MixedPatch
public import UniqueCFT.Model.Loop.MixedBuffer
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Entropy.Pulse.Platform

/-! In the estimate for removing a patch, all the distant classical
records can be treated as full quantum records. Only the local
classical part needs to be retained on the large side of the fee. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {U W V B P D E T : Set ℂ}

theorem Entropy.Planar.PlanePartition.promote (h : PlanePartition U W V)
    (ho : IsOpen P) (hc : Narrow.CurveCover (frontier P)) (hi : P ⊆ W) :
    PlanePartition ((U ∪ W) \ closure P) P V where
  left := (h.left.union h.center).sdiff isClosed_closure
  center := ho
  right := h.right
  left_center := disjoint_left.mpr fun _ hz hp => hz.2 (subset_closure hp)
  left_right := disjoint_left.mpr fun _ hz hv => hz.1.elim
    (fun hu => disjoint_left.mp h.left_right hu hv)
    (fun hw => disjoint_left.mp h.center_right hw hv)
  center_right := h.center_right.mono_left hi
  left_curve := by
    have hu : Narrow.CurveCover (frontier (U ∪ W)) :=
      (h.left_curve.union h.center_curve).mono
        ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
    have hp : Narrow.CurveCover (frontier (closure P)ᶜ) := by
      rw [frontier_compl]
      exact hc.mono frontier_closure_subset
    rw [sdiff_eq]
    exact (hu.union hp).mono
      ((frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
  center_curve := hc
  right_curve := h.right_curve
  seam := by
    apply (h.seam.union hc).mono
    intro z hz
    by_cases hu : z ∈ U ∪ W
    · exact .inr ⟨by_contra fun hn => hz (.inl (.inl ⟨hu,hn⟩)),
        fun hp => hz (.inl (.inr (interior_subset hp)))⟩
    exact .inl fun hw => hw.elim hu (fun hv => hz (.inr hv))

namespace GNS

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem mixed_promote_patch (h : PlanePartition U W V) (hl : PlanePartition B P D)
    (hp : P ⊆ W) (ht : IsOpen T) (hT : (U ∪ W) \ closure (B ∪ P) ⊆ T) :
    mixed hμ hR U W ≤ mixed hμ hR (B ∪ T) P := by
  let C := (U ∪ W) \ closure P
  have hc := h.promote hl.center hl.center_curve hp
  have hu : U ⊆ C := by
    have hd : closure P ⊆ Uᶜ :=
      closure_minimal (disjoint_left.mp (h.left_center.mono_right hp).symm) h.left.isClosed_compl
    exact fun _ hz => ⟨.inl hz,fun he => hd he hz⟩
  apply (mixed_mono_partition hμ hR h hc hu Subset.rfl).trans
  have hk : Narrow.CurveCover (C \ (C ∩ (B ∪ T))) := by
    apply hl.left_curve.mono
    rintro z ⟨hz,hn⟩
    refine ⟨by_contra fun he => hn ⟨hz,.inr (hT ⟨hz.1,?_⟩)⟩,
      fun hb => hn ⟨hz,.inl (interior_subset hb)⟩⟩
    rw [closure_union]
    exact fun hw => hw.elim he hz.2
  have he := curve_fill hμ hR (hc.left.inter (hl.left.union ht)) hc.left inter_subset_left hk
  unfold mixed
  rw [he]
  exact join_mono ((completed_local hμ hR).isotone inter_subset_right) le_rfl

theorem mixed_fee_le (h : PlanePartition U W V) (hl : PlanePartition B P D)
    (hp : P ⊆ W) (he : E ⊆ D) (ht : IsOpen T) (hT : (U ∪ W) \ closure (B ∪ P) ⊆ T)
    (hd : Disjoint T E) :
    chargeAt (vacuum R) (mixed hμ hR B P) (mixed hμ hR U W)
      (planeNet (completedGround hμ hR).net E) ≤
    chargeAt (vacuum R) (mixed hμ hR B P) (mixed hμ hR (B ∪ T) P)
      (planeNet (completedGround hμ hR).net E) := by
  have hm := completed_local hμ hR
  have ha := (mixed_local hμ hR hl).mono le_rfl ((hm.isotone he).trans (le_join_left _ _))
  refine chargeAt_le_of_interval (vacuum_information R).unit le_rfl
    (mixed_promote_patch hμ hR h hl hp ht hT) ha ?_
  exact (hm.locality (disjoint_union_left.mpr ⟨hl.left_right.mono_right he,hd⟩)).join_left
    (ha.mono (le_join_right _ _) le_rfl)

theorem localPatch_of_fee (h : PlanePartition U W V) (hl : PlanePartition B P D)
    (hb : B ⊆ U) (hp : P ⊆ W) (he : E ⊆ D) (hn : B.Nonempty) (hE : Bornology.IsBounded E)
    (ht : IsOpen T) (hT : (U ∪ W) \ closure (B ∪ P) ⊆ T) (hd : Disjoint T E)
    (hu : mixed hμ hR B P = (mixed hμ hR D P).commutant)
    (hf : chargeAt (vacuum R) (mixed hμ hR B P) (mixed hμ hR (B ∪ T) P)
      (planeNet (completedGround hμ hR).net E) ≠ ⊤) :
    LocalPatch hμ hR U W E :=
  fun _ => ⟨hE,B,P,D,hl,hb,hp,he,hn,hu,
    ne_top_of_le_ne_top hf (mixed_fee_le hμ hR h hl hp he ht hT hd)⟩

end GNS
end UniqueCFT
end
