module

public import UniqueCFT.Entropy.Inner.Crown.SweepFrame
public import UniqueCFT.Geometry.Crown.SweepScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A horizontal strip just below the fixed tangencies belongs to
every stadium. A narrower band extends outwards by four disk radii
and protects the deep opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real Metric UniqueCFT.Entropy.Sweep

variable {n : ℕ} {N b e r a : ℝ} {g : Layout} {z : ℂ}

private theorem Track.chord_stadium (h : g.Track n N b e) (hr : r ∈ Icc b e)
    (ha : 0 ≤ a) (hx : |z.re| ≤ g.X+a)
    (hu : (r*g.s+a)^2 + (z.im+r*g.c)^2 < r^2) : z ∈ g.stadium r := by
  have hp := h.pos hr
  have hy : |z.im+r*g.c| < r := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hp.le,sq_abs]
    linarith only [hu,sq_nonneg (r*g.s+a)]
  have hw : r*g.s+a < chord r (z.im+r*g.c) := by
    rw [chord,Real.lt_sqrt (add_nonneg (mul_nonneg hp.le g.sine) ha)]
    linarith only [hu]
  simp only [stadium,mem_ofPred_eq,mem_tube,Complex.sub_im,Complex.sub_re,
    anchor,span,sub_neg_eq_add]
  obtain ⟨hl,hh⟩ := abs_le.mp hx
  exact ⟨hy,by linarith only [hl,hw],by linarith only [hh,hw]⟩

private theorem Track.height_pos (h : g.Track n N b e) (hr : r ∈ Icc b e)
    (hy : -5*g.d ≤ z.im) : 0 ≤ z.im + r*g.c := by
  linarith only [hy,h.small hr,g.d_pos,mul_le_mul_of_nonneg_left g.cosine (h.pos hr).le]

theorem Track.band_stadium (h : g.Track n N b e) (hr : r ∈ Icc b e)
    (hx : |z.re| ≤ g.X) (hy : -5*g.d ≤ z.im) (hneg : z.im < 0) :
    z ∈ g.stadium r := by
  refine h.chord_stadium hr le_rfl (by rwa [add_zero]) ?_
  have hl := (sq_lt_sq₀ (h.height_pos hr hy) (mul_nonneg (h.pos hr).le g.c_pos.le)).mpr
    (show z.im+r*g.c < r*g.c by linarith only [hneg])
  linarith only [hl,congrArg (fun x => r^2*x) g.unit]

theorem Track.patch_stadium (h : g.Track n N b e) (hr : r ∈ Icc b e) :
    g.patch ⊆ g.stadium r := by
  rintro z ⟨hx,hy,hz⟩
  refine h.chord_stadium hr (by linarith only [g.d_pos] : 0 ≤ 4*g.d) hx ?_
  have ht : z.im+r*g.c ≤ r*g.c-g.d := by linarith only [hz]
  have hl := pow_le_pow_left₀ (h.height_pos hr hy) ht 2
  have hd := mul_pos (h.pos hr) g.d_pos
  linarith only [hl,congrArg (fun x => r^2*x) g.unit,
    mul_le_mul_of_nonneg_left g.small hd.le,mul_le_mul_of_nonneg_left g.cosine hd.le,
    mul_le_mul_of_nonneg_left (h.small hr) g.d_pos.le,hd]

private def endpoint (g : Layout) (j : Bool) (r : ℝ) : ℂ :=
  ⟨axis j (g.X-r*g.s),-(r*g.c)⟩

private theorem center_distance (j : Bool) (hr : g.d ≤ r) :
    dist (g.center j) (endpoint g j r) = r - g.d := by
  apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr hr)).mp
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  simp only [center,endpoint,← sq,← axis_sub (j := j),← sq_abs (axis j _),axis_abs,sq_abs]
  linarith only [congrArg (fun x => (r-g.d)^2*x) g.unit]

private theorem Track.disk_stadium (h : g.Track n N b e) (hr : r ∈ Icc b e) (j : Bool) :
    g.disk j ⊆ g.stadium r := by
  intro z hz
  have he : dist z (endpoint g j r) < r := by
    have ht := dist_triangle z (g.center j) (endpoint g j r)
    rw [center_distance j (by linarith only [g.d_pos,h.small hr])] at ht
    linarith only [ht,show dist z (g.center j) < g.d from hz]
  have hl : -(g.span r) ≤ 0 := neg_nonpos.mpr (mul_nonneg zero_le_two (sub_nonneg.mpr (h.space hr)))
  apply (mem_tube_iff_exists hl).mpr
  have hc : ∃ t ∈ Icc (-(g.span r)) 0, g.anchor r + (t : ℂ) = endpoint g j r := by
    cases j
    · refine ⟨_,⟨le_rfl,hl⟩,?_⟩
      apply Complex.ext <;> simp [endpoint,anchor,span,axis]
      ring
    · exact ⟨0,⟨hl,le_rfl⟩,by simp [anchor,endpoint,axis]⟩
  obtain ⟨t,ht,hc⟩ := hc
  refine ⟨t,ht,?_⟩
  rwa [sub_sub,hc,← dist_eq_norm]

theorem Track.joint_stadium (h : g.Track n N b e) (hr : r ∈ Icc b e) :
    g.joint ⊆ g.stadium r :=
  union_subset (h.disk_stadium hr true) (h.disk_stadium hr false)

end UniqueCFT.Geometry.Crown.Layout
end
