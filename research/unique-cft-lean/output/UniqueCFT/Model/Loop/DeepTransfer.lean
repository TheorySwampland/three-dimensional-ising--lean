module

public import UniqueCFT.Model.Loop.Deep
public import UniqueCFT.Model.Loop.Reverse
public import UniqueCFT.Lattice.Curve.OuterReading
public import UniqueCFT.Entropy.Pulse.Charge

/-! Recovery at a deep opening of either orientation. The opening is
allowed to be empty or to contain the entire exterior of a bounded
set. The exterior of the assembled windows may also be empty. All
seams are removed in the original physical reading and in the net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra
open GNS.Spectrum Set Filter Real Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {X H C : Set ℂ}

theorem deep_transfer (h : FixedArmLimit hμ hR α t)
    (ox : IsOpen X) (oh : IsOpen H) (oc : IsOpen C)
    (bx : Bornology.IsBounded X) (bc : Bornology.IsBounded C)
    (bh : Bornology.IsBounded H ∨ Bornology.IsBounded Hᶜ)
    (dxh : Disjoint X H) (dxc : Disjoint X C) (dhc : Disjoint H C)
    (fx : CurveCover (frontier X)) (fh : CurveCover (frontier H)) (fc : CurveCover (frontier C))
    (he : Exact (planeNet (completedGround hμ hR).net) H)
    (hu : ExactUnions (planeNet (completedGround hμ hR).net) X H C)
    (hs : Disjoint (closure H) (closure (closure (X ∪ H))ᶜ)) :
    Converges (fun n => reading (planeEntropy ν) (exp (t n)) X H C)
      (chargeAt (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net (closure (X ∪ C ∪ H))ᶜ)
        (planeNet (completedGround hμ hR).net (closure (X ∪ H))ᶜ)
        (planeNet (completedGround hμ hR).net H)) := by
  rcases C.eq_empty_or_nonempty with rfl|hcn
  · rw [union_empty,chargeAt_self]
    refine ⟨by simp,?_⟩
    simp only [reading,Geometry.conditional,magnify,image_empty,union_empty,
      add_sub_cancel_right,sub_self,ENNReal.toReal_zero]
    exact tendsto_const_nhds
  rcases H.eq_empty_or_nonempty with rfl|hhn
  · rw [GNS.charge_deep hμ hR ox oh oc bc dxh dxc dhc fh fc hu,charge,
      ← GNS.union_plane hμ hR ox oh,union_empty,chargeAt_self]
    refine ⟨by simp,?_⟩
    simp only [reading,Geometry.conditional,magnify,image_empty,union_empty,
      add_sub_cancel_left,sub_self,ENNReal.toReal_zero]
    exact tendsto_const_nhds
  have hx : Window X := ⟨ox.measurableSet,bx⟩
  have hc : Window C := ⟨oc.measurableSet,bc⟩
  have hf := cover_union (cover_union fx fc) fh
  have hfull : Exact (planeNet (completedGround hμ hR).net) (X ∪ C ∪ H) := by
    rw [union_right_comm]
    exact hu.full
  rcases bh with bh|bh
  · exact h.deep_reading hx ⟨oh.measurableSet,bh⟩ hc oh hhn
      (disjoint_union_right.mpr ⟨dxh.symm,dhc⟩) he hu.left hfull hs (cover_union fx fh) hf
  let M := planeNet (completedGround hμ hR).net
  let D := (closure (X ∪ C ∪ H))ᶜ
  let T := (closure (X ∪ C ∪ D))ᶜ
  have od : IsOpen D := isClosed_closure.isOpen_compl
  have ot : IsOpen T := isClosed_closure.isOpen_compl
  have dd : Disjoint (X ∪ C ∪ H) D :=
    disjoint_left.mpr fun _ he hd => hd (subset_closure he)
  obtain ⟨dxd',dhd⟩ := disjoint_union_left.mp dd
  obtain ⟨dxd,dcd⟩ := disjoint_union_left.mp dxd'
  have bd : Bornology.IsBounded D := bh.subset (disjoint_left.mp dhd.symm)
  have fd : CurveCover (frontier D) := by
    unfold D
    rw [frontier_compl]
    exact hf.mono frontier_closure_subset
  have d₁ : Disjoint H (X ∪ C ∪ D) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨dxh.symm,dhc⟩,dhd⟩
  have h₁ : H ⊆ T := by
    have h' : closure (X ∪ C ∪ D) ⊆ Hᶜ :=
      closure_minimal (disjoint_left.mp d₁.symm) oh.isClosed_compl
    exact fun _ hz hw => h' hw hz
  have h₂ : T ⊆ closure H := by
    intro z hz
    have h' : z ∈ closure (X ∪ C ∪ H) :=
      by_contra fun hn => hz (subset_closure (.inr hn))
    rw [closure_union] at h'
    exact h'.resolve_left fun hw => hz (closure_mono subset_union_left hw)
  have st : CurveCover (T \ H) := fh.mono fun _ hz =>
    ⟨h₂ hz.1,fun hi => hz.2 (interior_subset hi)⟩
  have os : OffSeam T H := ⟨_,st,fun _ hz =>
    ⟨fun he => by_contra fun hn => hz ⟨he,hn⟩,fun he => h₁ he⟩⟩
  have ht : M T = M H := GNS.curve_fill hμ hR oh ot h₁ st
  have hi : C ∪ D ⊆ (closure (X ∪ H))ᶜ := by
    have h' : closure (X ∪ H) ⊆ Cᶜ := closure_minimal
      (disjoint_left.mp (disjoint_union_left.mpr ⟨dxc,dhc⟩)) oc.isClosed_compl
    exact union_subset (fun _ hc hx => h' hx hc) (compl_subset_compl.mpr
      (closure_mono (union_subset_union subset_union_left Subset.rfl)))
  have hm := GNS.completed_local hμ hR
  have hd' : Disjoint (X ∪ H) C := disjoint_union_left.mpr ⟨dxc,dhc⟩
  have he₁ : Exact M (C ∪ D) := by
    unfold D
    rw [union_comm C,union_right_comm X C H]
    exact GNS.exact_outside_add hμ hR oc hd' fc hu.left
  have he₂ : Exact M (X ∪ C ∪ D) := by
    unfold D
    rw [union_comm (X ∪ C),union_comm (X ∪ C) H]
    exact GNS.exact_outside_add hμ hR (ox.union oc)
      (disjoint_union_right.mpr ⟨dxh.symm,dhc⟩) (cover_union fx fc) he
  have eq : M (C ∪ D) = M (closure (X ∪ H))ᶜ := by
    unfold M D
    rw [union_comm C,union_right_comm X C H,GNS.union_plane hμ hR
      isClosed_closure.isOpen_compl oc,GNS.rejoin_outside hμ hR oc hd' fc hu.left,
      ← hu.left.eq hm,VonNeumannAlgebra.commutant_commutant]
  have ht' := h.deep_reverse_of_union hx hc ⟨od.measurableSet,bd⟩ oc od
    (hcn.mono subset_union_left) (disjoint_union_right.mpr ⟨dxc,dxd⟩) dcd
    hfull.outside he₁ he₂ (hs.symm.mono (closure_mono hi) (closure_minimal h₂ isClosed_closure))
    (cover_union (cover_union fx fc) fd)
  refine ht'.congr (.of_forall fun _ =>
    (OffSeam.refl X).conditional_eq os (.refl C) _ (exp_pos _)) ?_
  exact congrArg₂ (chargeAt (GNS.vacuum R) (M D)) eq ht

end UniqueCFT.FixedArmLimit
end
