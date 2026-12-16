module

public import UniqueCFT.Entropy.Curve.GateClip
import Mathlib.Tactic.Linarith

/-! A finite-sample bound for a cut with an arbitrary initial
spin record. The cost consists of one opening, twelve units for
the two guarded wings, one for the prior and one per component. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Set Partition Inner.Polygon.Rectangle

variable {ι : Type*} [DecidableEq ι] {X : Finset ι} {p : ι → ℂ}
  {S : Finset ι → Finset ι → ℝ} {c : ℝ} {g : Gate} {P B U V : Set ℂ}

theorem Opens.initial (h : g.Opens P B U V) (k : g.Cuts P)
    (hl : Law X S) (hf : g.Fees X S p c) (ha : g.Avoids p)
    (hu : ∀ i ∈ X, p i ∉ P) :
    cmi (S ∅) (clip X p U) (clip X p B) (clip X p V) ≤
      cmi (S ∅) (clip X p (g.wing false)) (clip X p g.joint)
        (clip X p (g.wing true)) + c := by
  have hi := ha.mono X h.inlet
  have ho := ha.mono X h.outlet
  have hd := disjoint X p k.disjoint
  have hb := hf h.deep
  have hP : clip X p P = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
    hu i ((mem_clip X p).mp hi).1 ((mem_clip X p).mp hi).2
  rw [clip_compl,clip_union,hP,Finset.empty_union,clip_union] at hb
  have ht := opening hl (sub _ _ _) (sub _ _ _) (sub _ _ _) (mono _ _ h.hole)
    (hd.mono hi ho) (disjoint X p h.left) (disjoint X p h.right) hb
  refine ht.trans (add_le_add (move_condition (hl.submodular _ (Finset.empty_subset _))
    hi ho ?_ ?_ hd) le_rfl)
  · rw [← clip_sdiff]
    exact ha.mono X h.middle
  · rw [← clip_sdiff,← clip_union,← clip_union]
    exact ha.mono X h.remainder

theorem Cuts.split (k : g.Cuts P) (hl : Law X S) (hf : g.Fees X S p c) :
    cmi (S ∅) (clip X p (g.ends false)) (clip X p g.joint)
        (clip X p (g.ends true)) ≤
      ∑ i ∈ Finset.range g.count, (cmi (S ∅) (clip X p (g.piece false i))
        (clip X p (g.base i)) (clip X p (g.piece true i)) + c) := by
  rw [Gate.ends,Gate.ends,joint,clip_collect,clip_collect,clip_collect]
  refine hl.conditional_split_many (Finset.empty_subset _) ?_ ?_
  · intro i hi
    rw [Finset.sdiff_empty]
    exact Finset.union_subset (Finset.union_subset (sub _ _ _) (sub _ _ _)) (sub _ _ _)
  · intro i hi
    have hh := hf (k.groups i hi)
    simp only [group,before,clip_union,clip_collect] at hh
    exact hh

theorem Cuts.recover (k : g.Cuts P) (hl : Law X S) (hf : g.Fees X S p c)
    (ha : g.Avoids p) :
    let W := clip X p P
    cmi (S W) (clip (X \ W) p (g.wing false)) (clip (X \ W) p g.joint)
      (clip (X \ W) p (g.wing true)) ≤
    cmi (S ∅) (clip X p (g.ends false)) (clip X p g.joint)
      (clip X p (g.ends true)) + 12*c + c := by
  dsimp only
  let W := clip X p P
  have hw : W ⊆ X := sub X p P
  have hb := hf k.prior_free
  have he (i : Bool) : clip (X \ W) p (g.keep i) ∪ clip (X \ W) p (g.guard i) =
      clip (X \ W) p (g.restore i) := (clip_union _ _ _ _).symm
  have hu : clip (X \ W) p (g.restore false ∪ g.joint ∪ g.restore true) =
      clip X p (g.restore false ∪ g.joint ∪ g.restore true) := by
    rw [clip_unread,Finset.sdiff_eq_self_of_disjoint hb.disjoint.symm]
  have hi := hl.conditional_cut_pinned hw (k.finite_cut (hf.after hw)) (c := c)
    (by rw [he,he,← clip_union,← clip_union,hu]; exact hb)
  rw [he,he,after_clip X p k.central_free] at hi
  rw [after_clip X p k.central_free]
  refine hi.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  exact (hl.submodular _ (Finset.empty_subset _)).cmi_mono
    ((clip_subset p (Finset.sdiff_subset : X \ W ⊆ X) _).trans (ha.mono X (k.pieces false)))
    ((clip_subset p (Finset.sdiff_subset : X \ W ⊆ X) _).trans (ha.mono X (k.pieces true)))
    (Inner.Polygon.Rectangle.disjoint _ _ k.ends)

theorem Opens.finite (h : g.Opens P B U V) (k : g.Cuts P)
    (hl : Law X S) (hf : g.Fees X S p c) (ha : g.Avoids p) :
    cmi (S (clip X p P)) (clip X p U) (clip X p B) (clip X p V) ≤
      (14 + (g.count:ℝ))*c +
      ∑ i ∈ Finset.range g.count, cmi (S ∅) (clip X p (g.piece false i))
        (clip X p (g.base i)) (clip X p (g.piece true i)) := by
  have hw := sub X p P
  have hu (i) (hi : i ∈ X \ clip X p P) : p i ∉ P :=
    fun hp => (Finset.mem_sdiff.mp hi).2
      ((mem_clip X p).mpr ⟨(Finset.mem_sdiff.mp hi).1,hp⟩)
  have hi := h.initial k (hl.after hw) (hf.after hw) ha hu
  rw [after_empty,after_clip X p (h.prior.mono_right
    (subset_union_left.trans subset_union_left)),after_clip X p (h.prior.mono_right
    (subset_union_right.trans subset_union_left)),after_clip X p (h.prior.mono_right
    subset_union_right)] at hi
  have hr := k.recover hl hf ha
  dsimp only at hr
  have hs := k.split hl hf
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  linarith only [hi,hr,hs]

end UniqueCFT.Entropy.Sweep.Curve.Gate
end
