module

public import UniqueCFT.Model.Loop.RecordShrink
public import UniqueCFT.Model.Loop.GateSide
public import UniqueCFT.Lattice.Curve.RegionGroup

/-! One may first keep a larger common record and then cut it back
at positive distance. In particular the first local side uses exactly
the inside comparison already needed for the distant extension. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Narrow Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {A B K P L : Set ℂ} {g : Gate}

namespace Entropy.Sweep.Curve.Gate

theorem separated.restrict (h : g.separated A B) (hi : P ⊆ B) : g.separated A P := by
  rcases h with h|h
  · exact Or.inl fun x hx hs => ⟨(h x hx hs).1,fun y hy => (h x hx hs).2 y (hi hy)⟩
  exact Or.inr fun y hy => h y (hi hy)

theorem Cuts.opposite_mark (hg : g.Cuts P) (hs : CurveCover g.seam) (hw : g.Bounded)
    (i : Bool) : Disjoint (closure (g.mark i)) (closure (g.joint ∪ g.wing (!i))) := by
  have ho := (hw.wing (!i)).isOpen.union hw.joint.isOpen
  have he : g.wing (!i) ∪ g.joint ⊆ (g.guard i ∪ g.wing i)ᶜ := by
    rintro z hz hh
    rcases hz with h|h <;> rcases hh with k|k
    · exact disjoint_left.mp (hg.guards_wing _ _) k h
    · exact disjoint_left.mp (hg.across _) k h
    · exact disjoint_left.mp (hg.guard_joint _) k h
    exact disjoint_left.mp (hg.central _) k h
  rw [union_comm g.joint,mark,closure_union]
  exact disjoint_union_left.mpr
    ⟨((hg.cut_free i).restrict he).closure hs (hw.cut i).isOpen ho,
      (hg.guard_free i).closure hs (hw.guard i).isOpen ho⟩

end Entropy.Sweep.Curve.Gate

namespace FixedArmLimit

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α t)

include h

theorem trim_record (ha : Region A) (hk : Region K) (hp : Region P)
    (hd : Disjoint A K) (hi : P ⊆ K)
    (hg : Disjoint (closure A) (closure (K \ closure P)))
    (he : MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A K) :
    MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A P :=
  h.mixedExact_shrink (hk.windows ha Region.empty hd.symm (disjoint_empty _) (disjoint_empty _))
    hp.isOpen ha.curve hk.curve hp.curve hi hg he

theorem mask_record (ha : Region A) (hk : Region K) (hp : Region P)
    (hd : Disjoint A P) (hi : P ⊆ K)
    (hg : Disjoint (closure A) (closure (K \ closure (A ∪ P))))
    (he : MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      A (K \ closure A)) :
    MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A P := by
  have hh : closure A ⊆ Pᶜ := closure_minimal (disjoint_left.mp hd) hp.isOpen.isClosed_compl
  refine h.trim_record ha (hk.remove ha) hp (disjoint_left.mpr
    fun _ hz hw => hw.2 (subset_closure hz)) (fun _ hz => ⟨hi hz,fun he => hh he hz⟩) ?_ he
  rw [closure_union] at hg
  apply hg.mono_right
  apply closure_mono
  intro x hx
  exact ⟨hx.1.1,fun hu => hu.elim hx.1.2 hx.2⟩

theorem first_near_of_marks (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hw : g.Bounded)
    (he : MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      (g.joint ∪ g.near false) g.marks) :
    MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      (g.joint ∪ g.near false) (g.mark false) := by
  have hn : g.near false ⊆ g.wing false := sdiff_subset.trans (hg.keep_inside _)
  have hd := ((hg.opposite_mark hs hw true).symm).mono_left
    (closure_mono (union_subset_union Subset.rfl hn))
  have hm := disjoint_union_right.mpr
    ⟨(hg.restore_joint false).mono_left (hg.mark_inside false),hg.mark_near false⟩
  refine h.trim_record (hw.joint.union (hw.near false)) hw.marks (hw.mark false)
    (disjoint_union_right.mpr ⟨hm.symm,hd.mono subset_closure subset_closure⟩)
    subset_union_left ?_ he
  exact hd.mono_right (closure_mono fun _ hz =>
    hz.1.resolve_left (fun h => hz.2 (subset_closure h)))

theorem first_near (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hw : g.Bounded)
    (hf : g.FarDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) false) :
    MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      (g.joint ∪ g.near false) (g.mark false) :=
  h.first_near_of_marks hg hs hw hf.inside

end FixedArmLimit
end UniqueCFT
end
