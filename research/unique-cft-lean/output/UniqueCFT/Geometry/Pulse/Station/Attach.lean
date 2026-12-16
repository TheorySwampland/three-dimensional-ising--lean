module

public import UniqueCFT.Geometry.Pulse.Station.Chart
public import UniqueCFT.Geometry.Pulse.Short.AnnularSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Flattening a portion of a section along a straight seam.
The old graph already contains the base of the box. A point of its
fixed boundary sees the larger planar box spacelike, which suffices
for a uniform bound against the smaller closed box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Short Set

variable {w x : ℝ} {A : Set Point} {g : Profile} {F : Slice} {p : Point}

private theorem baseline (hs : F.StableOn A) (hw : 0 < w)
    (hi : develop (Short.box (4*w)) ⊆ A)
    (ha : A ⊆ region g) (hx : |x| ≤ w) (hg : g x = 0) :
    plane ⟨x,0⟩ ∈ F.graph := by
  let t := F.height ⟨x,0⟩
  have ht : t = 0 := by
    by_contra he
    let y := min w |t|
    have hy : 0 < y := lt_min hw (abs_pos.mpr he)
    have hm : y ≤ w := min_le_left _ _
    have hq : (-t,x,t) ∈ F.graph := by
      change F.height ⟨x,(-t+t)/2⟩ = (t- -t)/2
      rw [neg_add_cancel,zero_div,show (t- -t)/2 = t by ring]
    have hp : plane ⟨x,y⟩ ∈ develop (Short.box (4*w)) := by
      change (⟨x,y⟩ : ℂ) ∈ plane ⁻¹' develop (Short.box (4*w))
      rw [plane_develop]
      exact ⟨abs_lt.mp (by linarith only [hx,hw] : |x| < 4*w),hy,by linarith only [hm,hw]⟩
    have hn : ¬spacelike (plane ⟨x,y⟩) (-t,x,t) := by
      have hl := pow_le_pow_left₀ hy.le (min_le_right w |t|) 2
      change y^2 ≤ |t|^2 at hl
      rw [sq_abs] at hl
      simp only [spacelike,plane,sub_self]
      linarith only [hl]
    have hu := ha (hs _ (hi hp) _ hq hn)
    have hv : 0 < -t := pos_of_mem hu
    have hu' : g x < t+(x-x)^2/(-t) := lt_cover hu x
    rw [hg,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hu'
    exact (neg_neg_of_pos hu').not_ge hv.le
  change F.height (position (plane ⟨x,0⟩)) = time (plane ⟨x,0⟩)
  rw [position_plane,time_plane]
  exact ht

private theorem baseline_bound (hw : 0 < w) {z : ℂ}
    (hz : z ∈ closure (Short.box w))
    (hs : ∀ y ∈ Short.box (4*w), 0 < square p (plane y)) :
    square p (plane ⟨z.re,0⟩) ≤ 5 * square p (plane z) := by
  rw [box_closed hw] at hz
  have hx := abs_le.mp hz.1
  have hy : z.im ∈ Icc 0 w := hz.2
  rcases hy.1.eq_or_lt with hd|hd
  · have hh : 0 ≤ square p (plane z) := by
      have hcont : Continuous (fun y : ℂ => square p (plane y)) := by
        unfold square plane
        fun_prop
      refine closure_minimal (s := Short.box (4*w)) (t := {y | 0 ≤ square p (plane y)})
        (fun _ h => (hs _ h).le) (isClosed_le continuous_const hcont) ?_
      rw [box_closed (by positivity)]
      exact ⟨hz.1.trans (by linarith only [hw]),hy.1,hy.2.trans (by linarith only [hw])⟩
    rw [show (⟨z.re,0⟩ : ℂ) = z from Complex.ext rfl hd]
    linarith only [hh]
  have he : 0 < square p (plane z) := hs z
    ⟨⟨by linarith only [hx.1,hw],by linarith only [hx.2,hw]⟩,hd,by linarith only [hy.2,hw]⟩
  rcases le_or_gt (p.1+p.2.2) 0 with hv|hv
  · simp only [square,plane] at he ⊢
    linarith only [he,mul_nonpos_of_nonneg_of_nonpos hd.le hv,sq_nonneg z.im]
  rcases le_or_gt (4*w) (p.1+p.2.2) with ht|ht
  · have hh := hs ⟨z.re,2*z.im⟩
      ⟨⟨by linarith only [hx.1,hw],by linarith only [hx.2,hw]⟩,by linarith only [hd],
        by linarith only [hy.2,hw]⟩
    simp only [square,plane] at he hh ⊢
    linarith only [hh,he,mul_le_mul_of_nonneg_left ht hd.le,
      mul_le_mul_of_nonneg_left hy.2 hd.le,sq_nonneg z.im]
  have haway : ¬ p.2.1 ∈ Ioo (-(4*w)) (4*w) := by
    intro h
    have h₀ := hs ⟨p.2.1,(p.1+p.2.2)/2⟩ ⟨h,by linarith only [hv],by linarith only [ht,hw]⟩
    simp only [square,plane,sub_self] at h₀
    linarith only [h₀,sq_nonneg (p.1-p.2.2)]
  have hu := mul_le_mul_of_nonneg_right ht.le hd.le
  have h₀ := mul_le_mul_of_nonneg_left hy.2 hw.le
  rcases lt_or_ge p.2.1 (4*w) with h|h
  · have hl : p.2.1 ≤ -(4*w) := le_of_not_gt (fun hh => haway ⟨hh,h⟩)
    have hh := hs ⟨z.re-w,z.im⟩
      ⟨⟨by linarith only [hx.1,hw],by linarith only [hx.2,hw]⟩,hd,by linarith only [hy.2,hw]⟩
    simp only [square,plane] at he hh ⊢
    linarith only [he,hh,hu,h₀,mul_le_mul_of_nonneg_left hl hw.le,
      mul_le_mul_of_nonneg_left hx.1 hw.le,sq_nonneg z.im,sq_nonneg w]
  have hh := hs ⟨z.re+w,z.im⟩
    ⟨⟨by linarith only [hx.1,hw],by linarith only [hx.2,hw]⟩,hd,by linarith only [hy.2,hw]⟩
  simp only [square,plane] at he hh ⊢
  linarith only [he,hh,hu,h₀,mul_le_mul_of_nonneg_left h hw.le,
    mul_le_mul_of_nonneg_left hx.2 hw.le,sq_nonneg z.im,sq_nonneg w]

theorem Enclosed.attach (h : Enclosed A) (hw : 0 < w) (hi : develop (Short.box (4*w)) ⊆ A)
    (ha : A ⊆ region g) (hg : ∀ x, |x| ≤ w → g x = 0) :
    ∃ F : Slice, F.StableOn A ∧ plane '' closure (Short.box w) ⊆ F.graph := by
  obtain ⟨E,he,hd,hf⟩ := h
  obtain ⟨f,ht⟩ := he.slice
  have hb : Bound E (plane '' closure (Short.box w)) := by
    obtain ⟨K,hK,hh⟩ := f.bound
    refine ⟨5*K,by positivity,?_⟩
    rintro p hp _ ⟨z,hz,rfl⟩
    have hx : |z.re| ≤ w := ((box_closed hw) ▸ hz :
      z ∈ {z | |z.re| ≤ w ∧ z.im ∈ Icc 0 w}).1
    have hq := hh p (ht hp) _ (baseline (hf f ht) hw hi ha hx (hg _ hx))
    rw [time_plane] at hq ⊢
    refine hq.trans ?_
    rw [mul_comm 5,mul_assoc]
    refine mul_le_mul_of_nonneg_left (baseline_bound hw hz ?_) hK.le
    intro y hy
    have hy' : plane y ∈ A := hi (show y ∈ plane ⁻¹' develop (Short.box (4*w)) by
      rwa [plane_develop])
    exact space_symm (of_not_not fun hn => disjoint_left.mp hd (hf f ht _ hy' _ (ht hp) hn) hp)
  obtain ⟨σ,hσ⟩ := (he.union (bound_plane _) hb).slice
  exact ⟨σ,hf σ (subset_union_left.trans hσ),subset_union_right.trans hσ⟩

end UniqueCFT.Geometry.Pulse.Slice
end
