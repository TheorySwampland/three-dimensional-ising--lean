module

public import UniqueCFT.Conformal.Pressure.Rail
public import UniqueCFT.Geometry.Pulse.RailPad
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! Horizontal transport of the small-increment density. Enlarge the
interval on both sides so that even a point on the fixed part of the
rail lies strictly inside. After transport, dropping the two extra tails
gives the local room for the lower wedge by itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra UniqueCFT.Modular.Inclusion MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : VonNeumannAlgebra H} {b : Profile} {I : Set ℝ} {C x : ℝ}

theorem LocalDensity.horizontal (d : LocalDensity G X b I C) (K : Kinematics G)
    (hΩ : ‖G.vacuum‖ = 1) (t : ℝ) :
    LocalDensity G (conjugate (K.weyl.op (-t) 0) X) (translateProfile b t)
      ((fun y => y+t) ⁻¹' I) C where
  bounded := by
    obtain ⟨M,hM⟩ := d.bounded
    exact ⟨M,fun y => hM (y+t)⟩
  small := by
    obtain ⟨ρ,hρ,hr⟩ := d.small
    refine ⟨ρ,hρ,fun f hf hc hi hm => ?_⟩
    have hu (y : ℝ) (hy : translateProfile f (-t) y ≠ 0) : y ∈ I := by
      have h : y + -t + t ∈ I := hi (y + -t) hy
      rwa [neg_add_cancel_right] at h
    obtain ⟨ha,hb⟩ := hr _ (hf.translateRight (-t))
      (hc.comp_homeomorph (Homeomorph.addRight (-t))) hu (fun y => hm (y + -t))
    have he : translateProfile (b + translateProfile f (-t)) t = translateProfile b t + f := by
      funext y
      simp [translateProfile]
    have hp := ha.conjugate (K.weyl.op (-t) 0)
    rw [horizontal_opposite,he] at hp
    refine ⟨hp,?_⟩
    rw [stepCost,← chargeAt_fixed _ hΩ (K.vacuum_weyl (-t) 0),
      horizontal_opposite,horizontal_opposite,he] at hb
    simpa only [stepCost,translateProfile,integral_add_right_eq_self] using hb

theorem LocalRoom.horizontal (d : LocalRoom G X b x) (K : Kinematics G)
    (hΩ : ‖G.vacuum‖ = 1) (t : ℝ) :
    LocalRoom G (conjugate (K.weyl.op (-t) 0) X) (translateProfile b t) (x-t) := by
  obtain ⟨Y,g,J,D,hY,ho,hx,hd,he⟩ := d
  refine ⟨_,_,_,_,conjugate_mono _ hY,ho.preimage (continuous_id.add continuous_const),
    ?_,hd.horizontal K hΩ t,he.translateRight t⟩
  change x-t+t ∈ J
  rwa [sub_add_cancel]

variable {K : Kinematics G} {D : CutData K.system} {a L t : ℝ}

theorem lower_after_pad (s : Rails a L) (ht : 0 ≤ t) :
    s.lower ⊆ weylMove (-t) 0 '' (s.pad ht).lower := by
  rintro p hp
  refine ⟨weylMove t 0 p,?_,by simp [weylMove,nullMove]⟩
  have he : (s.pad ht).k = translate (-t) s.k := by
    funext y
    simp only [Rails.pad,translate,sub_eq_add_neg,add_comm y]
  rw [Rails.lower,he,← translate_region,neg_neg]
  exact ⟨shiftRail a p,hp,by simp [shiftRail,weylMove,nullMove]⟩

theorem RailRoom.plain (w : ∀ L, RailRoom D a L) (hΩ : ‖G.vacuum‖ = 1)
    {i j : Rails.GuardedPair a L} (e : i ≤ j) (x : ℝ) :
    LocalRoom G (G.net.alg i.val.lower) j.val.g x := by
  let t := |x| + 1
  have ht : 0 ≤ t := by unfold t; positivity
  let s := Rails.mixed (show i.val ≤ j.val from e)
  let q : Rails.GuardedPair a (L+t+t) :=
    ⟨s.pad ht,(i.property.mixed j.property e).pad ht⟩
  have hx : x+t ∈ Ioo 0 (L+t+t) := by
    unfold t
    exact ⟨by linarith only [neg_le_abs x],by linarith only [le_abs_self x,s.length]⟩
  have h := ((w _).upper (le_refl q) _ hx).horizontal K hΩ t
  have he : translateProfile q.val.g t = j.val.g := by
    funext y
    change j.val.g (y+t-t) = j.val.g y
    rw [add_sub_cancel_right]
  rw [he,add_sub_cancel_right] at h
  obtain ⟨Y,g,I,C,hY,hu⟩ := h
  refine ⟨Y,g,I,C,le_trans ?_ hY,hu⟩
  refine le_trans ?_ (conjugate_mono _ (le_join_left _ _))
  rw [K.weyl_image _ _ _ q.val.open_lower]
  exact G.net.mono (lower_after_pad s ht)

end UniqueCFT.Entropy.Pressure
end
