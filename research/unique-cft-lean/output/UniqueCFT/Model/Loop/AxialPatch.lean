module

public import UniqueCFT.Model.Loop.MixedClip
public import UniqueCFT.Model.Loop.MixedFee
public import UniqueCFT.Lattice.Planar.Mixed.Axial

/-! A pair of inward cones gives exact mixed duality on a short
axial tube, even at a three-region junction. A finite fee against
its exterior removes any open piece in the initial cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set Narrow Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {U W V G E : Set ℂ} {q e : ℂ} {r l d κ Δ : ℝ}

theorem localPatch_of_clip (h : PlanePartition U W V)
    (ho : IsOpen G) (hb : Bornology.IsBounded G) (hc : CurveCover (frontier G))
    (hq : (U ∩ G).Nonempty) (he : E ⊆ V ∩ G)
    (hx : (mixed hμ hR (V ∪ (closure G)ᶜ) (W ∩ G)).commutant = mixed hμ hR (U ∩ G) (W ∩ G))
    (hf : chargeAt (vacuum R) (mixed hμ hR (U ∩ G) (W ∩ G))
      (mixed hμ hR ((U ∩ G) ∪ (closure G)ᶜ) (W ∩ G))
      (planeNet (completedGround hμ hR).net E) ≠ ⊤) :
    LocalPatch hμ hR U W E := by
  refine localPatch_of_fee hμ hR h (h.clip ho hc) inter_subset_left inter_subset_left
    (he.trans (inter_subset_left.trans subset_union_left)) hq
    (hb.subset (he.trans inter_subset_right)) isClosed_closure.isOpen_compl ?_
    (disjoint_left.mpr (fun _ hn hz => hn (subset_closure (he hz).2))) hx.symm hf
  intro z hz hg
  apply hz.2
  rw [← union_inter_distrib_right]
  apply _root_.mem_closure_iff.mpr
  intro O hO hOz
  obtain ⟨w,hw,hw'⟩ := _root_.mem_closure_iff.mp (show z ∈ closure G from hg)
    (O ∩ (U ∪ W)) (hO.inter (h.left.union h.center)) ⟨hOz,hz.1⟩
  exact ⟨w,hw.1,hw.2,hw'⟩

theorem mixed_axial (hs : IsScaleCovariant μ Δ) (h : PlanePartition U W V)
    (hu : InwardCone U q l κ e) (hv : InwardCone V q l κ (-e))
    (hq : q ∈ closure U) (hr : 0 < r) (hl : r ≤ l)
    (hd : 0 < d) (hd' : d ≤ r) (hk : d < κ * (r/2)) :
    let G := axialTube q e r d
    (mixed hμ hR (V ∪ (closure G)ᶜ) (W ∩ G)).commutant = mixed hμ hR (U ∩ G) (W ∩ G) :=
  mixed_clip hμ hR hs h axialTube.open_set (axialTube.bounded q hu.unit r d)
    (axialTube.cover q hu.unit hr.le d) (h.axial_inset hu hv hq hr hl hd hd' hk)

theorem axial_nonempty (e : ℂ) (hq : q ∈ closure U) (hr : 0 ≤ r) (hd : 0 < d) :
    (U ∩ axialTube q e r d).Nonempty := by
  obtain ⟨z,hz,hz'⟩ := _root_.mem_closure_iff.mp hq (ball q d) isOpen_ball (mem_ball_self hd)
  exact ⟨z,hz',axialTube.contains hr hz⟩

end UniqueCFT.GNS
end
