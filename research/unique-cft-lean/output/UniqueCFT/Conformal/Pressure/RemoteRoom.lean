module

public import UniqueCFT.Conformal.Pressure.Plain
public import UniqueCFT.Conformal.Pressure.UpperRoom
public import UniqueCFT.Conformal.Pressure.VerticalRoom
public import UniqueCFT.Geometry.Pulse.RemoteRail
public import UniqueCFT.Entropy.Pulse.FlatSeam
import Mathlib.Tactic.Linarith

/-! A single truncation suffices along the entire lower rail. After
translation of the two null coordinates together, the horizontal
seam is removable in the original planar net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a L d : ℝ}

theorem remote_le_auxiliary (D : CutData K.system) (hh : Pulse.HorizontalRemoval G.net)
    (j : Rails a L) (hd : 0 < d) :
    ∃ n, conjugate (railShift D a) (G.net.alg (remote a n)) ≤
      conjugate (K.weyl.vertical a) (conjugate (K.weyl.op (-d) 0)
        (join (G.net.alg j.lower) (G.net.alg (tails a L)))) := by
  obtain ⟨n,hn⟩ := j.remote_plane_cover hd
  let S := j.lower ∪ tails a L
  have ho : IsOpen S := j.open_lower.union (open_tails _ _)
  let F := fun p : Point => (p.1-a,p.2.1+d,p.2.2-a)
  have hF : Continuous F := by unfold F; fun_prop
  have hi : G.net.alg (remote a n) ≤ G.net.alg (F ⁻¹' S) := by
    apply hh (a+a) _ _ (open_remoteWindow _ _)
    exact fun z hz he => ⟨_,ho.preimage hF,hn z hz he,le_rfl⟩
  have hw : IsOpen (weylMove (-d) 0 '' S) := by
    have he : weylMove (-d) 0 '' S = weylMove d 0 ⁻¹' S := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        simpa [weylMove,nullMove] using hq
      intro hp
      exact ⟨_,hp,by simp [weylMove,nullMove]⟩
    rw [he]
    exact ho.preimage (by unfold weylMove nullMove; fun_prop)
  refine ⟨n,(conjugate_mono _ hi).trans ?_⟩
  rw [← Pulse.alg_union _ j.open_lower (open_tails _ _), K.weyl_image _ _ _ ho,
    K.vertical_image _ _ hw, railShift, UniqueCFT.Modular.Table.translate_eq (N := G.net) D.covariant]
  apply G.net.mono
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨_,⟨F p,hp,rfl⟩,?_⟩
  change _ = (p.1 + -a,p.2.1+0,p.2.2+0)
  simp [F,weylMove,nullMove,sub_eq_add_neg]

theorem remote_room (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (hh : Pulse.HorizontalRemoval G.net) (hu : UpperRoom G a) (i : Rails a L) :
    ∃ n, ∀ x ∈ Ioo 0 L, LocalRoom G (conjugate (railShift D a)
      (G.net.alg (remote a n))) i.k x := by
  obtain ⟨d,hd,j,hj⟩ := i.remote_majorant
  obtain ⟨n,hn⟩ := remote_le_auxiliary D hh j.val hd
  have hgap : Direction (const a + translateProfile j.val.g d - i.k) := by
    obtain ⟨B,hB⟩ := j.val.bounded_g
    obtain ⟨M,hM⟩ := i.bounded_k
    refine ⟨sub_nonneg.mpr hj,
      (continuous_const.add (j.val.g_cont.comp (continuous_id.add continuous_const))).sub
        i.k_cont, a+B+M, fun y => ?_⟩
    change a+j.val.g (y+d)-i.k y ≤ a+B+M
    linarith only [(le_abs_self _).trans (hB (y+d)), (abs_le.mp (hM y)).1]
  refine ⟨n,fun x hx => ?_⟩
  have hx' : x+d ∈ Ioo 0 (L+d+d) := ⟨add_pos hx.1 hd,by linarith only [hx.2,hd]⟩
  have h := ((hu (le_refl j) _ hx').horizontal K hΩ d).vertical K hΩ a
  rw [add_sub_cancel_right] at h
  obtain ⟨Y,g,I,C,hY,ho,hx,he,hg⟩ := h
  refine ⟨Y,g,I,C,hn.trans hY,ho,hx,he,?_⟩
  simpa only [sub_add_sub_cancel] using hg.add hgap

end UniqueCFT.Entropy.Pressure
end
