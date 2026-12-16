module

public import UniqueCFT.Lattice.Narrow.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A positive distance level has an interior tangent ball at each
point. On a small patch where these balls point upward, horizontal
projection controls every chord of the level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.CurveCover

open Set Metric

variable {A U : Set ℂ} {t : ℝ} {z w p : ℂ}

private theorem dist_square (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re)^2 + (z.im - w.im)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem cone_chord (ht : 0 < t) (hw : dist w z ≤ t/2) (hp : dist z p = t)
    (hu : t ≤ dist w p) (hv : t/2 ≤ p.im - z.im) :
    w.im-z.im ≤ 5 * |w.re-z.re| := by
  rcases le_total w.im z.im with hy|hy
  · exact (sub_nonpos.mpr hy).trans (mul_nonneg (by norm_num) (abs_nonneg _))
  have hx : |p.re-z.re| ≤ t := by
    rw [← hp,dist_comm,dist_eq_norm,← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hm : -(t * |w.re-z.re|) ≤ (p.re-z.re) * (w.re-z.re) := by
    apply neg_le.mp
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hb : dist w z ≤ |w.re-z.re| + (w.im-z.im) := by
    rw [dist_eq_norm]
    simpa only [Complex.sub_re,Complex.sub_im,abs_of_nonneg (sub_nonneg.mpr hy)] using
      Complex.norm_le_abs_re_add_abs_im (w-z)
  have ha := mul_le_mul hw hb dist_nonneg (half_pos ht).le
  rw [← sq,dist_square] at ha
  have he := pow_le_pow_left₀ dist_nonneg (hp.trans_le hu) 2
  rw [dist_square,dist_square] at he
  apply le_of_mul_le_mul_left _ ht
  linarith only [ha,he,hm,mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hy)]

def face (U A : Set ℂ) (t : ℝ) (f : ℂ → ℂ) : Set ℂ :=
  {z ∈ A | ∃ p ∈ closure U, dist z p = t ∧ t/2 ≤ (f p).im - (f z).im}

theorem face_cover (hb : Bornology.IsBounded A) (ht : 0 < t)
    (hd : ∀ z ∈ A, infDist z U = t) (ha : ∀ z ∈ A, ∀ w ∈ A, dist w z ≤ t/2)
    {f : ℂ → ℂ} (hf : Isometry f) : CurveCover (face U A t f) := by
  have hi (z : ℂ) (hz : z ∈ face U A t f) (w : ℂ) (hw : w ∈ face U A t f) :
      (f w).im - (f z).im ≤ 5 * |(f w).re - (f z).re| := by
    obtain ⟨hz,p,hp,he,hv⟩ := hz
    have hu : t ≤ dist w p := by
      rw [←hd w hw.1,←infDist_closure]
      exact infDist_le_dist_of_mem hp
    exact cone_chord ht ((hf.dist_eq w z).trans_le (ha z hz w hw.1))
      ((hf.dist_eq z p).trans he) (hu.trans_eq (hf.dist_eq w p).symm) hv
  apply of_projection (A := face U A t f) (hb.subset (fun _ h => h.1)) (Complex.continuous_re.comp hf.continuous)
  intro z hz w hw
  rw [←hf.dist_eq z w,dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Function.comp_apply,Function.comp_apply]
  have hv := hi z hz w hw
  rw [abs_sub_comm (f w).re] at hv
  have hm := abs_le.mpr (show -(5 * |(f z).re - (f w).re|) ≤ (f z).im - (f w).im ∧
      (f z).im - (f w).im ≤ 5 * |(f z).re - (f w).re| from
    ⟨by linarith only [hv],hi w hw z hz⟩)
  linarith only [hm]

end UniqueCFT.Narrow.CurveCover
end
