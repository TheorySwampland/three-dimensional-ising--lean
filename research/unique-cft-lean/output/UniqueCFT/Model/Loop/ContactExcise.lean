module

public import UniqueCFT.Model.Loop.ContactPuncture
public import UniqueCFT.Model.Loop.Group
public import UniqueCFT.Model.Loop.Fill
import UniqueCFT.Lattice.Planar.SeamLimit

/-!
The four complementary windows of a reverse cut. The ambient region
is an exact bounded neighborhood. The seams on
the two omitted wings disappear when the wings are restored.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Metric Bornology Narrow Entropy Entropy.Sweep Entropy.Pulse
open Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {B U V D X : Set ℂ}

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

private theorem restore_complement (hd : IsOpen D) (hu : IsOpen U) (hi : U ⊆ D)
    (hb : Disjoint U B) (hc : CurveCover (frontier U))
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) (D \ closure B)) :
    Curve.Exact (planeNet (completedGround hμ hR).net) ((D \ closure (B ∪ U)) ∪ U) := by
  have ht : closure B ⊆ Uᶜ :=
    closure_minimal (disjoint_left.mp hb.symm) hu.isClosed_compl
  apply exact_fill hμ hR ((hd.sdiff isClosed_closure).union hu) (hd.sdiff isClosed_closure)
    (union_subset (sdiff_subset_sdiff_right (closure_mono subset_union_left))
      (fun _ hz => ⟨hi hz,fun hh => ht hh hz⟩)) he
  apply hc.mono
  rintro z ⟨hz,hn⟩
  have hh : z ∈ closure (B ∪ U) := by_contra fun h => hn (Or.inl ⟨hz.1,h⟩)
  rw [closure_union] at hh
  exact ⟨hh.resolve_left hz.2,fun he => hn (Or.inr (interior_subset he))⟩

private theorem restore_unions (hw : Curve.Windows B U V)
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (hd : IsOpen D) (hi : B ∪ U ∪ V ⊆ D)
    (h₀ : Curve.Exact (planeNet (completedGround hμ hR).net) (D \ closure B))
    (h₁ : Curve.Exact (planeNet (completedGround hμ hR).net) (D \ closure (B ∪ U)))
    (h₂ : Curve.Exact (planeNet (completedGround hμ hR).net) (D \ closure (B ∪ V)))
    (h₃ : Curve.Exact (planeNet (completedGround hμ hR).net) (D \ closure (B ∪ U ∪ V))) :
    Curve.ExactUnions (planeNet (completedGround hμ hR).net)
      (D \ closure (B ∪ U ∪ V)) U V := by
  have hx : U ⊆ D := subset_union_right.trans (subset_union_left.trans hi)
  have hy : V ⊆ D := subset_union_right.trans hi
  refine ⟨h₃,?_,?_,?_⟩
  · rw [union_right_comm B U]
    exact restore_complement hμ hR hd hw.left hx
      (disjoint_union_right.mpr ⟨hw.base_left.symm,hw.gap⟩) hu h₂
  · exact restore_complement hμ hR hd hw.right hy
      (disjoint_union_right.mpr ⟨hw.base_right.symm,hw.gap.symm⟩) hv h₁
  rw [union_assoc,union_assoc B U]
  exact restore_complement hμ hR hd (hw.left.union hw.right) (union_subset hx hy)
    (disjoint_union_left.mpr ⟨hw.base_left.symm,hw.base_right.symm⟩)
    ((hu.union hv).mono ((frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))) h₀

end GNS

theorem FixedArmLimit.exact_reverse_cutout (h : FixedArmLimit hμ hR α t)
    (hw : Curve.Windows B U V) (_hc : CurveCover (frontier B))
    (hu : CurveCover (frontier U)) (hv : CurveCover (frontier V))
    (hd : IsOpen D) (hb : IsBounded D) (hi : closure (B ∪ U ∪ V) ⊆ D)
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) D)
    (hs : ∀ A : Set Bool, ∃ X c, IsOpen X ∧ CurveCover (frontier X) ∧ Curve.Inset X c ∧
      closure X = closure (B ∪ ⋃ i ∈ A, if i then V else U)) :
    Curve.ExactUnions (planeNet (completedGround hμ hR).net)
      (D \ closure (B ∪ U ∪ V)) U V := by
  have hf (A : Set Bool) : Curve.Exact (planeNet (completedGround hμ hR).net)
      (D \ closure (B ∪ ⋃ i ∈ A, if i then V else U)) := by
    obtain ⟨X,c,ho,hc',ht,hx⟩ := hs A
    have hi' : B ∪ ⋃ i ∈ A, (if i then V else U) ⊆ B ∪ U ∪ V := by
      refine union_subset (subset_union_left.trans subset_union_left) (iUnion₂_subset fun i _ => ?_)
      cases i
      · exact subset_union_right.trans subset_union_left
      exact subset_union_right
    rw [← hx]
    exact h.exact_cutout hd hb he ho hc'
      (hx.subset.trans ((closure_mono hi').trans hi)) ht
  refine GNS.restore_unions hμ hR hw hu hv hd (subset_closure.trans hi) ?_ ?_ ?_ ?_
  · simpa using hf ∅
  · simpa using hf {false}
  · simpa using hf {true}
  have hall : (⋃ i ∈ ({false,true} : Set Bool), if i then V else U) = U ∪ V := by
    ext z
    simp only [mem_iUnion,Bool.exists_bool,mem_insert_iff,mem_singleton_iff,ite_true,ite_false,
      Bool.false_eq_true,Bool.true_eq_false,mem_union]
    exact ⟨fun h => h.imp (fun e => e.choose_spec) (fun e => e.choose_spec),
      fun h => h.imp (fun e => ⟨Or.inl trivial,e⟩) (fun e => ⟨Or.inr trivial,e⟩)⟩
  simpa only [hall,union_assoc] using hf {false,true}

end UniqueCFT
end
