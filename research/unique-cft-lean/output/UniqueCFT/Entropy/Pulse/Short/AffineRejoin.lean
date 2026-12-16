module

public import UniqueCFT.Entropy.Pulse.Short.Rejoin
public import UniqueCFT.Entropy.Pulse.Short.Screen
public import UniqueCFT.Geometry.Pulse.Short.AffineRest

/-! Exact rejoining in a fixed frame with unbounded Lipschitz tails.
The same aperture as for a compact change works in both wedge orders.
No bound on the magnitude of the remote change enters the proof. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Aperture

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord.Algebra Set Sweep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {S : System H} {Ω : H} {w : ℝ} {f g : Profile}

theorem affine_opposite_le (hh : HorizontalRemoval N) (hp : Propagates N)
    (h : AffineRemote w g) (k : Small w f) :
    N.alg (opposite (g+f)) ≤ join (N.alg (opposite f)) (N.alg (leftover w 0)) := by
  apply N.generate _ _ (isOpen_opposite _)
  intro p hmem
  obtain ⟨b,hb,hbf,hp'⟩ := k.below hmem
  obtain ⟨σ,ht,ha⟩ := h.slice hb
  apply hp.local_of_causal σ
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

theorem affine_generated (hh : HorizontalRemoval N) (hr : PlanarRigid Ω (planeNet N))
    (hl : Local N.alg) (hp : Propagates N) (h : AffineRemote w g) (k : Small w f) :
    N.cut (g+f) ≤ join (piece N w f) (N.alg (leftover w g)) := by
  apply N.generate _ _ (isOpen_region _)
  intro p hmem
  obtain ⟨b,hb,hfb,hp'⟩ := k.above hmem
  obtain ⟨σ,ht,ha⟩ := h.slice hb
  apply hp.local_of_causal σ
  intro q hq hn
  have hu := ht.above hq hp' hn
  rcases section_split h.pos ha hq with he|he|⟨z,hz,rfl⟩
  · have hg : q ∈ region g := region_anti (le_add_of_nonneg_right hb.nonneg) (ht.pos hq hu)
    exact ⟨_,leftover_open w g,⟨hg,he⟩,le_join_right _ _⟩
  · have hv := h.center_forward hb he ht hq hu
    exact ⟨_,(isOpen_region f).inter (isOpen_develop (open_rectangle (-w) w w)),
      ⟨region_anti hfb hv.1,hv.2⟩,(inner hl w f).trans (le_join_left _ _)⟩
  obtain ⟨U,ho,hm,he⟩ := across_plane hh hr h.pos ((isOpen_region f).inter (isOpen_region g))
    ⟨k.annulus hz hu,h.annulus hz hu⟩ (show 0 < z.im from hu)
  exact ⟨U,ho,hm,he.trans (join_mono
    ((N.mono (inter_subset_inter_left _ inter_subset_left)).trans (inner hl w f))
    (N.mono (inter_subset_inter_left _ inter_subset_right)))⟩

theorem affine_rejoin (D : CutData S) (hh : HorizontalRemoval S.net)
    (hr : PlanarRigid Ω (planeNet S.net)) (hp : Propagates S.net)
    (h : AffineRemote w g) (k : Small w f) :
    join (piece S.net w f) (S.net.alg (leftover w g)) = S.net.cut (g+f) := by
  refine le_antisymm (join_le.mpr ⟨?_,S.net.mono (h.retain k)⟩)
    (affine_generated hh hr D.locality hp h k)
  have he := anti (affine_opposite_le hh hp h k)
  rw [← D.dual (h.continuous.add k.continuous) (h.sum_subquadratic k),
    VonNeumannAlgebra.commutant_commutant] at he
  exact he

end UniqueCFT.Entropy.Pulse.Aperture
end
