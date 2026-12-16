module

public import UniqueCFT.Model.Loop.MixedInset
public import UniqueCFT.Lattice.Planar.Mixed.Clip
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Entropy.Curve.MixedExact

/-! Recover local mixed duality on the original open sets after
using an inward contraction on their filled versions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {U W V G B P D : Set ℂ} {c : ℂ} {Δ : ℝ}

theorem mixedExact_of_partition (h : PlanePartition B P D)
    (he : (mixed hμ hR D P).commutant = mixed hμ hR B P) :
    Sweep.Curve.MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR) B P := by
  have hd := PlanePartition.away_closure h.right
    (disjoint_union_right.mpr ⟨h.left_right.symm,h.center_right.symm⟩)
  have hi : D ⊆ (closure (B ∪ P))ᶜ := disjoint_left.mp hd
  exact (anti (join_mono ((completed_local hμ hR).isotone hi) le_rfl)).trans_eq he

theorem mixed_clip (hs : IsScaleCovariant μ Δ) (h : PlanePartition U W V) (ho : IsOpen G)
    (hb : Bornology.IsBounded G) (hc : CurveCover (frontier G))
    (hi : MixedInset (interior (closure U) ∩ G)
      (interior (closure V) ∪ (closure G)ᶜ) c) :
    (mixed hμ hR (V ∪ (closure G)ᶜ) (W ∩ G)).commutant = mixed hμ hR (U ∩ G) (W ∩ G) := by
  have he := mixed_inset hμ hR hs (h.filled.clip ho hc) (.inl (hb.subset inter_subset_right)) hi
  let M := planeNet (completedGround hμ hR).net
  have hx : M (interior (closure U) ∩ G) = M (U ∩ G) := by
    apply curve_fill hμ hR (h.left.inter ho) (isOpen_interior.inter ho)
      (inter_subset_inter (PlanePartition.into_fill h.left) Subset.rfl)
    apply h.left_curve.mono
    exact fun _ hz => ⟨interior_subset hz.1.1,fun hu => hz.2 ⟨interior_subset hu,hz.1.2⟩⟩
  have hy : M (interior (closure V) ∪ (closure G)ᶜ) = M (V ∪ (closure G)ᶜ) := by
    apply curve_fill hμ hR (h.right.union isClosed_closure.isOpen_compl)
      (isOpen_interior.union isClosed_closure.isOpen_compl)
      (union_subset_union (PlanePartition.into_fill h.right) Subset.rfl)
    apply h.right_curve.mono
    intro z hz
    exact ⟨interior_subset (hz.1.resolve_right (fun hh => hz.2 (.inr hh))),
      fun hv => hz.2 (.inl (interior_subset hv))⟩
  unfold M at hx hy
  unfold mixed at he ⊢
  rwa [hx,hy] at he

end UniqueCFT.GNS
end
