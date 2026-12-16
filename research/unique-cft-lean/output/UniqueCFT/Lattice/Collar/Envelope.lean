module

public import UniqueCFT.Lattice.Collar.Mesh
public import UniqueCFT.Entropy.Curve.Frame
import Mathlib.Tactic.Linarith

/-! Actual open wings with controlled boundaries, and their common
placement on opposite sides of the two radial cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Probe

open Set Real Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Narrow

def swung (b : ℝ) (A : Set ℂ) := rotation (swivel b) '' A

structure Envelope (R b δ h : ℝ) (U V : Set ℂ) : Prop where
  windows : Curve.Windows (ball 0 R) U V
  left : reserve R b δ \ closedBall 0 R ⊆ U
  right : crown R b δ h ⊆ V
  rear : U ⊆ Chart.rear R (8*b) 68
  front : V ⊆ Chart.front R (8*b) 68 (h/R)
  left_curve : CurveCover (frontier U)
  right_curve : CurveCover (frontier V)
  turned_left : CurveCover (frontier (swung b U))
  turned_right : CurveCover (frontier (swung b V))
  gap : Disjoint (closure U) (closure V)
  across : ∃ ρ > 0, Band.AcrossDisk R (guide b) (8*b) ρ (swung b U) (swung b V)

variable {R b δ h c : ℝ} {P Q U V : Set ℂ}

theorem swung_frame (b : ℝ) (U : Set ℂ) :
    Curve.frame (swivel b) 0 ⁻¹' swung b U = U := by
  rw [show Curve.frame (swivel b) 0 = rotation (swivel b) by ext z; simp [Curve.frame],swung]
  exact preimage_image_eq _ (rotation _).injective

theorem swung_inv (b : ℝ) (U : Set ℂ) :
    swung b U = Curve.frame (swivel b)⁻¹ 0 ⁻¹' U := by
  ext z
  obtain ⟨w,rfl⟩ := (rotation (swivel b)).surjective z
  have he : rotation (swivel b)⁻¹ (rotation (swivel b) w) = w := by
    rw [rotation_apply,rotation_apply,← mul_assoc,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_mul]
  simp only [swung,mem_image,(rotation _).injective.eq_iff,exists_eq_right,
    mem_preimage,Curve.frame,sub_zero,he]

theorem Envelope.turned (e : Envelope R b δ h U V) :
    Curve.Windows (ball 0 R) (swung b U) (swung b V) := by
  have he := e.windows.frame (swivel b)⁻¹ 0
  rwa [Curve.frame_disk,map_zero,← swung_inv,← swung_inv] at he

private theorem lower {f : ℂ → ℝ} (hf : Continuous f) (hb : Bornology.IsBounded U)
    (hp : ∀ z ∈ closure U, 0 < f z) : ∃ ε > 0, ∀ z ∈ U, ε ≤ f z := by
  rcases (closure U).eq_empty_or_nonempty with he|he
  · exact ⟨1,one_pos,fun _ hz => (show False by
      have hh := subset_closure hz
      rw [he] at hh
      exact hh).elim⟩
  obtain ⟨x,hx,hm⟩ := hb.isCompact_closure.exists_isMinOn he hf.continuousOn
  exact ⟨f x,hp x hx,fun _ hz => hm (subset_closure hz)⟩

theorem Short.envelope (g : Short R b δ h)
    (hp : Fits (reserve R b δ) (rearRoom R b) P c)
    (hq : Fits (closure (crown R b δ h)) (frontRoom R b h) Q c) :
    Envelope R b δ h (patch R P c) (patch R Q c) := by
  have hu := (bounded_mesh hp.finite c).subset (show patch R P c ⊆ mesh P c from sdiff_subset)
  have hv := (bounded_mesh hq.finite c).subset (show patch R Q c ⊆ mesh Q c from sdiff_subset)
  have hl : closure (patch R P c) ⊆ rearRoom R b := (closure_mono sdiff_subset).trans hp.inside
  have hr : closure (patch R Q c) ⊆ frontRoom R b h := (closure_mono sdiff_subset).trans hq.inside
  have hd : Disjoint (closure (patch R P c)) (closure (patch R Q c)) :=
    disjoint_left.mpr fun _ ha hb => (hl ha).2.1.not_ge (hr hb).2.1.le
  have hw : Curve.Windows (ball 0 R) (patch R P c) (patch R Q c) :=
    ⟨isOpen_ball,open_patch _ _ _,open_patch _ _ _,isBounded_ball,hu,hv,
      disjoint_left.mpr fun _ hx hy => hy.2 (ball_subset_closedBall hx),
      disjoint_left.mpr fun _ hx hy => hy.2 (ball_subset_closedBall hx),
      hd.mono subset_closure subset_closure⟩
  refine ⟨hw,sdiff_subset_sdiff_left hp.covers,?_,?_,?_,
    patch_cover hp.finite R c,patch_cover hq.finite R c,?_,?_,hd,?_⟩
  · intro z hz
    exact ⟨hq.covers (subset_closure hz),fun he =>
      (g.crown_radius hz).1.not_ge (mem_closedBall_zero_iff.mp he)⟩
  · exact fun _ hz => outside_rear g.initial ⟨hl (subset_closure hz),hz.2⟩
  · exact fun _ hz => outside_front g.initial ⟨hr (subset_closure hz),hz.2⟩
  · rw [swung,rotate_patch]
    exact patch_cover (hp.finite.image _) _ _
  · rw [swung,rotate_patch]
    exact patch_cover (hq.finite.image _) _ _
  obtain ⟨x,hx,hX⟩ := lower (continuous_cross b) hu (fun _ hz => (hl hz).2.1)
  obtain ⟨y,hy,hY⟩ := lower (continuous_cross b).neg hv (fun _ hz => neg_pos.mpr (hr hz).2.1)
  refine ⟨min x y / 2,half_pos (lt_min hx hy),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [LinearIsometryEquiv.norm_map]
    exact ⟨(lt_of_not_ge fun he => hz.2 (mem_closedBall_zero_iff.mpr he)).le,
      (hl (subset_closure hz)).1.le.trans (by linarith only [g.initial] : 12*R ≤ 20*R),
      (show 2*(min x y / 2) ≤ x by linarith only [min_le_left x y]).trans (hX z hz)⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [LinearIsometryEquiv.norm_map]
  refine ⟨(lt_of_not_ge fun he => hz.2 (mem_closedBall_zero_iff.mpr he)).le,
    (hr (subset_closure hz)).1.le.trans (by linarith only [g.initial] : 12*R ≤ 20*R),?_⟩
  change cross b z ≤ _
  have hh : y ≤ -cross b z := hY z hz
  linarith only [hh,min_le_right x y]

end UniqueCFT.Geometry.Collar.Probe
end
