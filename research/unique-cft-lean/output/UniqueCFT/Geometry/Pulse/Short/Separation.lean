module

public import UniqueCFT.Geometry.Pulse.Short.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized rectangle is spacelike to the test

For the low part of either tail use the transverse estimate in the
same sheared frame. A uniform positive lower bound on the normal
coordinate of the two tails would be false.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short.Platform

open Wedge Set

variable {a L C ρ s x : ℝ} {i : Rails a L} (p : Platform i C ρ s x)
  {q : Point} {z w : ℂ}

theorem cover_eq (hq : 0 < q.1) (y : ℝ) :
    cover (p.F q) y = (ρ/s)*(cover q (y+x) - i.g x - 2*p.B*y - s/(4*C)) := by
  rw [F_apply]
  simp only [cover,boost,nullMove,offset,div_div_eq_mul_div]
  have hρ := p.room.width
  have hs := p.room.height
  field_simp
  ring

private theorem upper (hq : 0 < q.1)
    (hg : i.g (z.re+x) + s/C ≤ cover q (z.re+x))
    (hz : |z.re| ≤ platformDepth C * ρ) (hu : z.im ∈ Icc 0 (platformDepth C * ρ))
    (hd : z.im < (p.F q).1) : spacelike (p.F q) (plane z) := by
  have hc := p.room.constant
  have hr := p.room.width
  have hs := p.room.height
  have h : 0 < C := zero_lt_one.trans_le hc
  have hw := hz.trans (mul_le_mul_of_nonneg_right (depth_width hc) hr.le)
  have he := p.rise (z.re+x)
  rw [p.flat z.re hw] at he
  have hf : s/(2*C) ≤ cover q (z.re+x) - i.g x - 2*p.B*z.re - s/(4*C) := by
    linarith only [hg,he,show s/C = 2*(s/(2*C)) by ring]
  have ht : z.im < cover (p.F q) z.re := by
    rw [p.cover_eq hq]
    refine (hu.2.trans_lt (depth_small' hc hr)).trans_le ?_
    exact le_trans (by field_simp; exact le_rfl)
      (mul_le_mul_of_nonneg_left hf (div_pos hr hs).le)
  have h₁ := hu.1.trans_lt hd
  rw [cover,← sub_lt_iff_lt_add',lt_div_iff₀ h₁] at ht
  simp only [spacelike,plane]
  by_cases hv : (p.F q).2.2 < z.im
  · linarith only [ht,mul_nonneg hu.1 (sub_nonneg.mpr hv.le)]
  · rcases lt_or_eq_of_le (le_of_not_gt hv) with ha | ha
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hd) (sub_pos.mpr ha)) (sq_nonneg _)
    · rw [← ha,sub_self,mul_zero,zero_add]
      rwa [← ha,sub_self,zero_mul] at ht

include p in
private theorem side (hz : |z.re| ≤ platformDepth C * ρ) : |z.re+x-x| ≤ ρ/C := by
  rw [add_sub_cancel_right]
  exact (hz.trans (mul_le_mul_of_nonneg_right (depth_width p.room.constant)
    p.room.width.le)).trans (width_small p.room.constant p.room.width)

private theorem lower (hq : q ∈ i.lower) (hz : |z.re| ≤ platformDepth C * ρ)
    (hu : z.im ∈ Icc 0 (platformDepth C * ρ)) : spacelike (p.F q) (plane z) := by
  have hc := p.room.constant
  have hr := p.room.width
  have hs := p.room.height
  have ht := p.room.lower hq (p.side hz)
  have hq' : 0 < q.1-a := pos_of_mem (show shiftRail a q ∈ region i.k from hq)
  have hh := sub_pos.mp hq'
  refine p.upper (i.pos.trans hh) ht hz hu ?_
  have hw : platformDepth C ≤ 1 := (depth_width hc).trans (width_one hc)
  refine (hu.2.trans (mul_le_of_le_one_left hr.le hw)).trans_lt ?_
  change ρ < q.1/(ρ/s)
  rw [lt_div_iff₀ (div_pos hr hs),← mul_div_assoc,div_lt_iff₀ hs,← sq]
  exact p.room.normal.trans_lt (mul_lt_mul_of_pos_right hh hs)

private theorem small (hw : w ∈ tailWindow a L) (hz : |z.re| ≤ platformDepth C * ρ)
    (hu : z.im ∈ Icc 0 (platformDepth C * ρ)) (hd : (p.F (plane w)).1 ≤ z.im) :
    spacelike (p.F (plane w)) (plane z) := by
  have hc := p.room.constant
  have hr := p.room.width
  have hs := p.room.height
  have h : 0 < C := zero_lt_one.trans_le hc
  have hw' : w.im ≤ ρ^2/(C*s) := by
    have he : w.im / (ρ/s) ≤ ρ/C := hd.trans (hu.2.trans ((mul_le_mul_of_nonneg_right
      (depth_width hc) hr.le).trans (width_small hc hr)))
    exact ((div_le_iff₀ (div_pos hr hs)).mp he).trans_eq (by ring)
  obtain ⟨hh,hv⟩ := p.frame.tail w hw hw'
  let r := p.F (plane w)
  have hq : 0 < r.1 := div_pos hw.1 (div_pos hr hs)
  have hy : width C * ρ ≤ |r.2.1| := by
    have ht : r.2.1 = w.re - x + p.B*w.im := by
      simp only [r,F_apply,nullMove,boost,plane]
      ring
    rw [ht]
    exact (width_small hc hr).trans hh
  have he : r.2.2 ≤ 4*C*ρ*(1+(r.2.1/ρ)^2) := by
    have ht := mul_le_mul_of_nonneg_left hv (div_pos hr hs).le
    have hl : r.2.2 =
        (ρ/s)*(w.im - i.g x - 2*p.B*(w.re-x) - p.B^2*w.im) - (ρ/s)*(s/(4*C)) := by
      simp only [r,F_apply,nullMove,boost,plane,offset]
      ring
    have hx : r.2.1 = w.re-x + p.B*w.im := by
      simp only [r,F_apply,nullMove,boost,plane]
      ring
    rw [hl,hx]
    refine (sub_le_self _ (by positivity)).trans (ht.trans ?_)
    rw [← mul_assoc,show ρ/s * (C*s) = C*ρ by field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_pos h hr]) (by positivity)
  have hsep := rectangle_clear hc hr hy hz
  rw [sub_sq_comm] at hsep
  have hle : (z.im-r.1)*(r.2.2-z.im) ≤
      platformDepth C * ρ * (4*C*ρ*(1+(r.2.1/ρ)^2)) := by
    refine (mul_le_mul_of_nonneg_left ((sub_le_self _ hu.1).trans he)
      (sub_nonneg.mpr hd)).trans ?_
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ hq.le).trans hu.2) (by positivity)
  change 0 < (r.1-z.im)*(r.2.2-z.im) + (r.2.1-z.re)^2
  linarith only [hle,hsep]

private theorem tails_plane (hw : w ∈ tailWindow a L) (hz : |z.re| ≤ platformDepth C * ρ)
    (hu : z.im ∈ Icc 0 (platformDepth C * ρ)) : spacelike (p.F (plane w)) (plane z) := by
  rcases lt_or_ge z.im (p.F (plane w)).1 with hd | hd
  · refine p.upper (q := plane w) hw.1 ?_ hz hu hd
    change i.g (z.re+x) + s/C ≤ w.im + (w.re-(z.re+x))^2/w.im
    rw [sub_sq_comm]
    linarith only [p.room.cap (z.re+x) (p.side hz) w hw]
  exact p.small hw hz hu hd

theorem separate (hq : q ∈ p.F '' (i.lower ∪ tails a L))
    (hz : |z.re| ≤ platformDepth C * ρ) (hu : z.im ∈ Icc 0 (platformDepth C * ρ)) :
    spacelike q (plane z) := by
  obtain ⟨u,hu'|hu',rfl⟩ := hq
  · exact p.lower hu' hz hu
  · have h (r : Point) : spacelike (p.F r) (plane z) ↔ spacelike r (p.F.symm (plane z)) := by
      simpa only [Homeomorph.apply_symm_apply] using p.spacelike_iff r (p.F.symm (plane z))
    exact (h u).mpr (spacelike_of_shadow hu' fun w hw => (h _).mp (p.tails_plane hw hz hu))

theorem separate_develop {A : Set ℂ} (hq : q ∈ p.F '' (i.lower ∪ tails a L))
    (hA : ∀ z ∈ A, |z.re| ≤ platformDepth C * ρ ∧ z.im ∈ Icc 0 (platformDepth C * ρ))
    {r : Point} (hr : r ∈ develop A) : spacelike q r :=
  space_symm (spacelike_of_shadow hr (fun z hz => space_symm
    (p.separate hq (hA z hz).1 (hA z hz).2)))

end UniqueCFT.Geometry.Pulse.Short.Platform
end
