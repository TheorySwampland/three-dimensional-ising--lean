module

public import UniqueCFT.Entropy.Pulse.Short.Seam
public import UniqueCFT.Entropy.Pulse.CircleSlice
public import UniqueCFT.Geometry.Wedge.Profile

/-!
# Rejoining a central aperture with a remote exterior

A minorant of the inner profile preserves a prescribed point on the
opposite side. A majorant does the same on the direct side. Hence the
two spacelike sections need not realize the same Lipschitz approximation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Aperture

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord.Algebra Set Sweep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {S : System H} {Ω : H} {w : ℝ} {f g : Profile}

theorem opposite_le (hh : HorizontalRemoval N) (hp : Propagates N)
    (h : Remote w g) (k : Small w f) :
    N.alg (opposite (g+f)) ≤ join (N.alg (opposite f)) (N.alg (leftover w 0)) := by
  apply N.generate _ _ (isOpen_opposite _)
  intro p hmem
  obtain ⟨b,hb,hbf,hp'⟩ := k.below hmem
  obtain ⟨t,ht,ha⟩ := h.slice hb
  apply hp.local_of_causal t
  intro q hq hn
  have hu := ht.below hq hp' hn
  rcases section_split h.pos ha hq with he|he|⟨z,_,rfl⟩
  · exact ⟨_,outside_open w,he,exterior hh k⟩
  · have hf : q ∈ opposite f :=
      region_anti (neg_le_neg hbf) (h.center_backward hb he ht hq hu)
    exact ⟨_,isOpen_opposite f,hf,le_join_left _ _⟩
  have he : plane z ∈ Geometry.Pulse.Short.outside w := by
    change z ∈ plane ⁻¹' develop (closure (Geometry.Pulse.Short.box w))ᶜ
    rw [plane_develop,box_closed h.pos]
    exact fun hz => not_lt_of_ge hz.2.1 hu
  exact ⟨_,outside_open w,he,exterior hh k⟩

theorem generated (hh : HorizontalRemoval N) (hr : PlanarRigid Ω (planeNet N))
    (hl : Local N.alg) (hp : Propagates N) (h : Remote w g) (k : Small w f) :
    N.cut (g+f) ≤ join (piece N w f) (N.alg (leftover w g)) := by
  apply N.generate _ _ (isOpen_region _)
  intro p hmem
  obtain ⟨b,hb,hfb,hp'⟩ := k.above hmem
  obtain ⟨t,ht,ha⟩ := h.slice hb
  apply hp.local_of_causal t
  intro q hq hn
  have hu := ht.above hq hp' hn
  rcases section_split h.pos ha hq with he|he|⟨z,hz,rfl⟩
  · have hg : q ∈ region g := region_anti (le_add_of_nonneg_right hb.nonneg) (ht.pos hq hu)
    exact ⟨_,leftover_open w g,⟨hg,he⟩,le_join_right _ _⟩
  · have hv := h.center_forward hb he ht hq hu
    exact ⟨_,(isOpen_region f).inter (isOpen_develop (open_rectangle (-w) w w)),
      ⟨region_anti hfb hv.1,hv.2⟩,(inner hl w f).trans (le_join_left _ _)⟩
  exact rim hh hr hl h k hz hu

theorem rejoin (D : CutData S) (hh : HorizontalRemoval S.net) (hr : PlanarRigid Ω (planeNet S.net))
    (hp : Propagates S.net) (h : Remote w g) (k : Small w f) :
    join (piece S.net w f) (S.net.alg (leftover w g)) = S.net.cut (g+f) := by
  refine le_antisymm (join_le.mpr ⟨?_,S.net.mono (h.retain k)⟩)
    (generated hh hr D.locality hp h k)
  have he := anti (opposite_le hh hp h k)
  rw [← D.dual (h.continuous.add k.continuous) (k.sum_subquadratic h),
    VonNeumannAlgebra.commutant_commutant] at he
  exact he

end UniqueCFT.Entropy.Pulse.Aperture
end
