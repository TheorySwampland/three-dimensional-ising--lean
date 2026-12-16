module

public import UniqueCFT.Model.Loop.MixedAnnulus
public import UniqueCFT.Model.Loop.ContactPuncture
public import UniqueCFT.Model.Loop.Reverse
public import UniqueCFT.Model.Loop.Outer

/-! Exactness of all four reverse windows after truncation inside an
exact outer room. Only a single intermediate collar must contract. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve GNS.Spectrum Set Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {A B U V D : Set ℂ} {c : ℂ}

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

theorem annular_window (ha : Region A) (hd : Region D) (hb : Region B)
    (hn : A.Nonempty) (hi : closure A ⊆ D) (hj : closure B ⊆ A)
    (ea : Exact (planeNet (completedGround hμ hR).net) A)
    (er : Exact (planeNet (completedGround hμ hR).net) (D \ closure A))
    (eb : Exact (planeNet (completedGround hμ hR).net) B) :
    Exact (planeNet (completedGround hμ hR).net) (D \ closure B) := by
  have hx : MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR) B ∅ := by
    simpa only [MixedExact,union_empty,join_diagonal_empty] using! eb
  have he := mixed_annulus hμ hR ha hd hb Region.empty (disjoint_empty _) hn hi
    (by rwa [union_empty]) ea er hx
  simpa only [MixedExact,union_empty,join_diagonal_empty] using! he

theorem annular_restore (hd : IsOpen D) (hu : Region U) (hi : U ⊆ D)
    (hb : Disjoint U B)
    (he : Exact (planeNet (completedGround hμ hR).net) (D \ closure B)) :
    Exact (planeNet (completedGround hμ hR).net) ((D \ closure (B ∪ U)) ∪ U) := by
  have ht : closure B ⊆ Uᶜ :=
    closure_minimal (disjoint_left.mp hb.symm) hu.isOpen.isClosed_compl
  apply exact_fill hμ hR ((hd.sdiff isClosed_closure).union hu.isOpen) (hd.sdiff isClosed_closure)
    (union_subset (sdiff_subset_sdiff_right (closure_mono subset_union_left))
      (fun _ hz => ⟨hi hz,fun hh => ht hh hz⟩)) he
  apply hu.curve.mono
  rintro z ⟨hz,hn⟩
  have hh : z ∈ closure (B ∪ U) := by_contra fun h => hn (Or.inl ⟨hz.1,h⟩)
  rw [closure_union] at hh
  exact ⟨hh.resolve_left hz.2,fun he => hn (Or.inr (interior_subset he))⟩

end GNS

theorem FixedArmLimit.annular_unions {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} (h : FixedArmLimit hμ hR α t)
    (ha : Region A) (hd : Region D) (hb : Region B) (hu : Region U) (hv : Region V)
    (hw : Windows B U V) (hn : A.Nonempty) (hi : closure A ⊆ D)
    (hj : closure (B ∪ U ∪ V) ⊆ A) (hs : Inset A c)
    (ed : Exact (planeNet (completedGround hμ hR).net) D)
    (eb : ExactUnions (planeNet (completedGround hμ hR).net) B U V) :
    ExactUnions (planeNet (completedGround hμ hR).net) (D \ closure (B ∪ U ∪ V)) U V := by
  have ea := GNS.outer_exact (h.outer_inset ha.isOpen ha.bounded hn hs)
  have er := h.exact_cutout hd.isOpen hd.bounded ed ha.isOpen ha.curve hi hs
  have he {X : Set ℂ} (hx : Region X) (hsub : X ⊆ B ∪ U ∪ V)
      (hex : Exact (planeNet (completedGround hμ hR).net) X) :=
    GNS.annular_window hμ hR ha hd hx hn hi ((closure_mono hsub).trans hj) ea er hex
  have ht := subset_closure.trans (hj.trans (subset_closure.trans hi))
  have hx : U ⊆ D := subset_union_right.trans (subset_union_left.trans ht)
  have hy : V ⊆ D := subset_union_right.trans ht
  refine ⟨he ((hb.union hu).union hv) Subset.rfl eb.full,?_,?_,?_⟩
  · rw [union_right_comm B U V]
    exact GNS.annular_restore hμ hR hd.isOpen hu hx
      (disjoint_union_right.mpr ⟨hw.base_left.symm,hw.gap⟩)
      (he (hb.union hv) (union_subset (subset_union_left.trans subset_union_left)
        subset_union_right) eb.right)
  · exact GNS.annular_restore hμ hR hd.isOpen hv hy
      (disjoint_union_right.mpr ⟨hw.base_right.symm,hw.gap.symm⟩)
      (he (hb.union hu) subset_union_left eb.left)
  rw [union_assoc,union_assoc B U]
  exact GNS.annular_restore hμ hR hd.isOpen (hu.union hv) (union_subset hx hy)
    (disjoint_union_left.mpr ⟨hw.base_left.symm,hw.base_right.symm⟩)
    (he hb (subset_union_left.trans subset_union_left) eb.base)

end UniqueCFT
end
