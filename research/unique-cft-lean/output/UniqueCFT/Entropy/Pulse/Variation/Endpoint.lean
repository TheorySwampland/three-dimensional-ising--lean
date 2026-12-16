module

public import UniqueCFT.Entropy.Pulse.Variation.Translate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equal terminal frames give exactly the same two stationary shoulders.
The comparison does not require either path to be straight at its endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Layer PulseWord Set

variable {R h τ k : ℝ} (s : Speed R h τ k) {p q : Path} {x : ℝ}

theorem offset_eq (R h τ k : ℝ) (he : Path.endpoint p = Path.endpoint q) (i : Bool) :
    offset R h τ k p i = offset R h τ k q i := by
  simp only [offset,duration,endBend,he]

include s in
theorem offset_nonneg (w : Path) (i : Bool) : 0 ≤ offset R h τ k w i := by
  rw [← axis_end s, ← axis_start s w i]
  exact (axis s w i).monotone (duration_nonneg s.step.le w)

include s in
theorem offset_pos (hp : p ≠ []) (i : Bool) : 0 < offset R h τ k p i := by
  have ht : 0 < duration h p := by
    cases p with
    | nil => exact (hp rfl).elim
    | cons j u =>
      rw [duration_cons]
      exact add_pos_of_pos_of_nonneg (s.step.trans_le (span_ge s.step j))
        (duration_nonneg s.step.le u)
  rw [← axis_end s,← axis_start s p i]
  exact (axis s p i).strictMono ht

theorem curve_before (w : Path) (i : Bool) (hx : x ≤ τ*h) :
    curve s w i x = orient i (R - orient i R) := by
  obtain ⟨hg,hk⟩ := s.profiles_before w hx
  cases i <;> simp [hg,hk]
  ring

theorem curve_after (w : Path) (i : Bool) (hx : offset R h τ k w i - τ*h ≤ x) :
    curve s w i x = orient i (R - orient i R +
      shear R h τ k w i (x - offset R h τ k w i)) := by
  let t := duration h w + (x - offset R h τ k w i)
  have ht : duration h w - τ*h ≤ t := by unfold t; linarith only [hx]
  obtain ⟨hb,hc⟩ := after k w s.step s.shoulder s.short ht
  have ha : x = axis s w i t := by
    rw [axis_apply,hb]
    unfold t offset
    ring
  conv_lhs => rw [ha,curve_axis,hb,hc]
  rw [shear]
  congr 1
  unfold t
  ring

theorem curve_near (he : Path.endpoint p = Path.endpoint q) (i : Bool)
    (hx : x ≤ τ*h ∨ offset R h τ k p i - τ*h ≤ x) : curve s p i x = curve s q i x := by
  rcases hx with hx|hx
  · rw [curve_before s _ i hx,curve_before s _ i hx]
  · rw [curve_after s p i hx,curve_after s q i (by rwa [← offset_eq R h τ k he i])]
    simp only [shear,offset,endBend,endDrift,duration,he]

include s in
theorem bend_bound (w : Path) (x : ℝ) :
    |pathBend h τ k w x| ≤ |k| * duration h w := by
  have hb : pathBend h τ k w 0 = 0 :=
    (before k w s.step s.shoulder s.short (mul_pos s.shoulder s.step).le).1
  have hm (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ duration h w) :
      |pathBend h τ k w t| ≤ |k| * duration h w := by
    have he := pathBend_sub_of_le k w s.step s.shoulder s.short ht
    rw [hb,sub_zero,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left ht' (abs_nonneg _))
  rcases le_total x 0 with hx|hx
  · rw [(before k w s.step s.shoulder s.short (hx.trans (mul_pos s.shoulder s.step).le)).1,
      ← hb]
    exact hm _ le_rfl (duration_nonneg s.step.le _)
  rcases le_total x (duration h w) with hu|hu
  · exact hm x hx hu
  rw [(after k w s.step s.shoulder s.short
    ((sub_le_self _ (mul_pos s.shoulder s.step).le).trans hu)).1,
    ← (trajectory_end k w s.step s.shoulder s.short).1]
  exact hm _ (duration_nonneg s.step.le _) le_rfl

theorem curve_lip (w : Path) (i : Bool) : Lip (curve s w i) := by
  have hh {f a : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (2 * pathBend h τ k w (a x)) x) :
      Lip f := by
    refine ⟨2 * (|k| * duration h w), fun x y => ?_⟩
    have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun t => 2 * pathBend h τ k w (a t)) (C := 2 * (|k| * duration h w))
      (fun t _ => (hf t).hasDerivWithinAt)
      (fun t _ => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left (bend_bound s w _) zero_le_two)
      convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using he
  cases i
  · simpa only [curve_false,Pi.neg_def,zero_sub] using
      (Lip.const (0:ℝ)).sub (hh (s.hasDerivAt_lower w))
  · exact hh (s.hasDerivAt_upper w)

theorem original (w : Path) : Outward s w (curve s w) :=
  ⟨curve_lip s w,le_rfl,fun _ => ⟨1,one_pos,fun _ _ => rfl⟩⟩

end UniqueCFT.Entropy.Pulse.Variation
end
