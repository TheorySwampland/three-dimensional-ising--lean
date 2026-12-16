module

public import UniqueCFT.Entropy.Pulse.Variation.Window
public import UniqueCFT.Entropy.Pulse.Short.Screen
import Mathlib.Tactic.Linarith

/-! Splitting the original segment and a larger box at the same
aperture. The initial segment may lie over a signed background.
Only the first null coordinate has to be positive. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation.Window

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {d w W : ℝ} {f g : Profile} {A A' B : Set Point} {σ : Slice}

private theorem nested (h : w ≤ W) : develop (Short.box w) ⊆ develop (Short.box W) := by
  apply develop_mono
  intro z hz
  exact ⟨⟨(neg_le_neg h).trans_lt hz.1.1,hz.1.2.trans_le h⟩,hz.2.1,hz.2.2.trans_le h⟩

theorem split_old (h : Window d g f A A' B) (hw : w ∈ Ioo d (2*d))
    (ho : N.alg (develop (Short.box w)) = Aperture.piece N w 0)
    (hs : σ.StableOn A) (hk : plane '' closure (Short.box w) ⊆ σ.graph)
    (hh : HorizontalRemoval N) (hr : Sweep.PlanarRigid Ω (planeNet N)) (hp : Propagates N) :
    join (Aperture.piece N w 0) (N.alg (A ∩ Short.outside w)) = N.alg A := by
  have hd := h.small.pos
  have hi : develop (Short.box w) ⊆ A :=
    (nested (show w ≤ 128*d by linarith only [hd,hw.2])).trans h.inside
  have he : Aperture.across N A w = join (Aperture.piece N w 0) (N.alg (A ∩ Short.outside w)) := by
    rw [Aperture.across,inter_eq_self_of_subset_right hi,ho]
  rw [← he]
  refine le_antisymm (join_le.mpr ⟨N.mono inter_subset_left,N.mono inter_subset_left⟩)
    ((hp σ _ _ h.initial (N.isOpen_localRegion _) ?_).trans (N.localRegion_le _))
  intro p h₀ q hq hn
  have ht := hs p h₀ q hq hn
  have hb : plane '' frontier (Short.box w) ⊆ σ.graph :=
    (image_mono frontier_subset_closure).trans hk
  rcases Slice.split_rim (open_rectangle _ _ _) hb hq with hy|hy|⟨z,_,rfl⟩
  · exact ⟨_,h.initial.inter (isOpen_develop (open_rectangle _ _ _)),⟨ht,hy⟩,le_join_left _ _⟩
  · exact ⟨_,h.initial.inter (outside_open w),⟨ht,hy⟩,le_join_right _ _⟩
  exact Aperture.across_plane hh hr (hd.trans hw.1) h.initial ht (pos_of_mem (h.upper ht))

theorem split_outer (h : Window d g f A A' B) (hw : w ∈ Ioo d (2*d))
    (hw' : W ∈ Ioo (64*d) (128*d))
    (ho : N.alg (develop (Short.box w)) = Aperture.piece N w 0)
    (hh : HorizontalRemoval N) (hr : Sweep.PlanarRigid Ω (planeNet N)) :
    join (N.alg (develop (Short.box W \ closure (Short.box w))))
      (Aperture.piece N w 0) = N.alg (develop (Short.box W)) := by
  have hd := h.small.pos
  have hi : develop (Short.box w) ⊆ develop (Short.box W) :=
    nested (by linarith only [hw.2,hw'.1,hd])
  have he : Aperture.across N (develop (Short.box W)) w =
      join (N.alg (develop (Short.box W \ closure (Short.box w)))) (Aperture.piece N w 0) := by
    rw [Aperture.across,inter_eq_self_of_subset_right hi,ho,Short.outside,← develop_inter,join_comm]
    rfl
  rw [← he]
  refine le_antisymm (join_le.mpr ⟨N.mono inter_subset_left,N.mono inter_subset_left⟩) ?_
  have hu : IsOpen (Short.box W) := open_rectangle _ _ _
  apply hh 0 _ _ hu
  intro z hz _
  have ht : plane z ∈ develop (Short.box W) := by
    change z ∈ plane ⁻¹' develop (Short.box W)
    rwa [plane_develop]
  exact Aperture.across_plane hh hr (hd.trans hw.1) (isOpen_develop hu) ht hz.2.1

end UniqueCFT.Entropy.Pulse.Variation.Window
end
