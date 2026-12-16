module

public import UniqueCFT.Entropy.Curve.Gate

/-! Restriction of a cut to a finite sample. All separated estimates
remain valid after any earlier common record has been read. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Set Partition Inner.Polygon.Rectangle

variable {ι : Type*} [DecidableEq ι] {X W : Finset ι} {p : ι → ℂ}
  {S : Finset ι → Finset ι → ℝ} {c : ℝ} {g : Gate} {P A B : Set ℂ}

def Fees (g : Gate) (X : Finset ι) (S : Finset ι → Finset ι → ℝ) (p : ι → ℂ) (c : ℝ) : Prop :=
  ∀ {A B : Set ℂ}, g.separated A B → Budget X S (clip X p A) (clip X p B) c

def Avoids (g : Gate) (p : ι → ℂ) := ∀ i, p i ∉ g.seam

omit [DecidableEq ι] in
theorem Avoids.mono (h : g.Avoids p) (X : Finset ι) (ha : A ⊆ B ∪ g.seam) :
    clip X p A ⊆ clip X p B := by
  intro i hi
  obtain ⟨hx,hp⟩ := (mem_clip X p).mp hi
  exact (mem_clip _ _).mpr ⟨hx,(ha hp).resolve_right (h i)⟩

omit [DecidableEq ι] in
theorem clip_subset (p : ι → ℂ) (hw : W ⊆ X) (A : Set ℂ) : clip W p A ⊆ clip X p A := by
  intro i hi
  obtain ⟨hx,hp⟩ := (mem_clip W p).mp hi
  exact (mem_clip _ _).mpr ⟨hw hx,hp⟩

theorem clip_unread (X W : Finset ι) (p : ι → ℂ) (A : Set ℂ) :
    clip (X \ W) p A = clip X p A \ W := by
  ext
  simp only [mem_clip,Finset.mem_sdiff]
  tauto

theorem after_clip (X : Finset ι) (p : ι → ℂ) (h : Disjoint P A) :
    clip (X \ clip X p P) p A = clip X p A := by
  rw [clip_unread,Finset.sdiff_eq_self_of_disjoint (disjoint X p h.symm)]

theorem Fees.after (hf : g.Fees X S p c) (hw : W ⊆ X) :
    g.Fees (X \ W) (Partition.after S W) p c := by
  intro A B h
  rw [clip_unread,clip_unread]
  exact (hf h).after hw

theorem clip_collect (X : Finset ι) (p : ι → ℂ) (A : ℕ → Set ℂ) (n : ℕ) :
    clip X p (collect A n) = prior (fun j => clip X p (A j)) n := by
  ext i
  simp only [mem_clip,collect,mem_iUnion,prior,Finset.mem_biUnion,Finset.mem_range]
  exact ⟨fun ⟨hi,j,hj,ha⟩ => ⟨j,hj,hi,ha⟩,
    fun ⟨j,hj,hi,ha⟩ => ⟨hi,j,hj,ha⟩⟩

theorem Cuts.finite_cut (h : g.Cuts P) (hf : g.Fees X S p c) :
    ConditionalCut X S (clip X p (g.wing false)) (clip X p (g.wing true))
      (clip X p g.joint) (clip X p (g.keep false)) (clip X p (g.keep true))
      (clip X p (g.guard false)) (clip X p (g.guard true))
      (fun _ => clip X p (g.cut false)) (fun _ => clip X p (g.cut true)) c := by
  refine ⟨sub _ _ _,sub _ _ _,sub _ _ _,Inner.Polygon.Rectangle.disjoint _ _ h.disjoint,
    Inner.Polygon.Rectangle.disjoint _ _ (h.central _),Inner.Polygon.Rectangle.disjoint _ _ (h.central _),?_,?_,Inner.Polygon.Rectangle.disjoint _ _ h.guards,
    mono _ _ (h.keep_inside _),mono _ _ (h.keep_inside _),
    fun _ => mono _ _ (h.cut_inside _),fun _ => mono _ _ (h.cut_inside _),
    ?_,?_,?_,?_,?_,?_⟩
  · rw [← clip_union,← clip_union,← clip_compl]
    exact mono _ _ (h.exterior _)
  · rw [← clip_union,← clip_union,← clip_compl]
    exact mono _ _ (h.exterior _)
  · rw [← clip_union]
    exact hf (h.guard_free false)
  · rw [← clip_union]
    exact hf (h.guard_free true)
  · intro _
    rw [← clip_union,← clip_compl]
    exact hf (h.cut_free false)
  · intro _
    rw [← clip_union,← clip_compl]
    exact hf (h.cut_free true)
  · rw [Finset.union_eq_left.mpr (Finset.Subset.refl _),← clip_sdiff,← clip_sdiff,← clip_union,← clip_union]
    exact hf (h.far_free false)
  · rw [Finset.union_eq_left.mpr (Finset.Subset.refl _),← clip_sdiff,← clip_sdiff,← clip_union,← clip_union]
    exact hf (h.far_free true)

end UniqueCFT.Entropy.Sweep.Curve.Gate
end
