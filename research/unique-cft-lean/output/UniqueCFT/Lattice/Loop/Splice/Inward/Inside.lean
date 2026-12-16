module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Vertical
public import UniqueCFT.Lattice.Loop.Splice.Inward.Curve
public import UniqueCFT.Entropy.Splice.Inward.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! In the interior strip the two curved additions occur inside
the large upper disk. Outside the support disk, the gap up to the
smaller upper circle is exhausted by the two original pockets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Anchor Curve Geometry.Collar.Chart

variable (p : Track) {z : ℂ}

theorem upper_sq (z : ℂ) (r : ℝ) :
    dist z (-pole r)^2 - r^2 = z.re^2 + z.im^2 - 2*r*z.im := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,pole]
  dsimp only
  ring

theorem upper_dist (z : ℂ) (r : ℝ) (hy : z.im ≤ r) :
    dist z (-pole r) ≤ |z.re| + (r-z.im) := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,pole,neg_neg,
    neg_zero,sub_zero]
  rw [abs_of_nonpos (sub_nonpos.mpr hy),neg_sub]

theorem lower_dist (z : ℂ) (r : ℝ) (hy : -r ≤ z.im) :
    dist z (pole r) ≤ |z.re| + (z.im+r) := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,pole,sub_zero,sub_neg_eq_add]
  rw [abs_of_nonneg (by linarith only [hy] : 0 ≤ z.im+r)]

theorem cap_iff (z : ℂ) :
    p.capRadius < dist z (-pole p.capRadius) ↔
      height p.r (z-pole p.r) < curvature * Geometry.Collar.Chart.gap p.r (z-pole p.r) := by
  rw [← sq_lt_sq₀ p.cap_pos.le dist_nonneg,← sub_pos,upper_sq,shifted_height,shifted_gap]
  have hc : 0 < curvature-1 := by unfold curvature; norm_num
  rw [← mul_pos_iff_of_pos_left hc]
  have he : (curvature-1)*p.capRadius = p.r := by
    rw [capRadius,mul_div_cancel₀ _ hc.ne']
  constructor <;> intro h <;> linarith only [h,congrArg (fun s => s*z.im) he]

theorem pocket_arcs (hz : z ∈ p.pocket) :
    p.r < dist z (pole p.r) ∧ p.capRadius < dist z (-pole p.capRadius) := by
  obtain ⟨hl,hu⟩ := p.pocket_height hz
  rw [height_norm,← dist_eq_norm,sub_pos] at hl
  exact ⟨(sq_lt_sq₀ p.rad.le dist_nonneg).mp hl,(p.cap_iff z).mpr hu⟩

theorem core_arcs (hz : z ∈ p.core) :
    p.r-p.ρ < dist z (pole p.r) ∧ p.capRadius < dist z (-pole p.capRadius) := by
  refine ⟨hz.2.2.2,?_⟩
  rcases hz.1 with h|h
  · have hy := (pole_below (z := z) (r := p.r) h).2.2
    rw [← sq_lt_sq₀ p.cap_pos.le dist_nonneg,← sub_pos,upper_sq]
    linarith only [mul_neg_of_pos_of_neg p.cap_pos hy,sq_nonneg z.re,sq_nonneg z.im]
  exact (p.pocket_arcs h.1).2

theorem flank_pocket (i : Bool) (hz : z ∈ p.flank i) (hx : |z.re| < p.ρ/2) :
    z ∈ p.pocket ∧ z ∉ closure (apron p.s p.d) := by
  have he : orient i z.re < p.ρ/2 :=
    ((le_abs_self _).trans_eq (abs_orient i _)).trans_lt hx
  have hh := hz.2.2.2.resolve_left he.not_ge
  cases i
  · exact ⟨Or.inl hh.1,hh.2⟩
  exact ⟨Or.inr hh.1,hh.2⟩

theorem flank_activity (z : ℂ) (hz : z ∈ p.flank false ∪ p.flank true)
    (hx : |z.re| ≤ p.ρ/4) : z.re^2+z.im^2 ≤ 2*p.s*z.im ∧ z.im < p.ρ := by
  obtain ⟨i,hi⟩ : ∃ i : Bool, z ∈ p.flank i :=
    hz.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨hm,hn⟩ := p.flank_pocket i hi (by linarith only [hx,p.size])
  have hb : ‖z‖ < p.d := (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    (by linarith only [hx,hi.1,p.size,p.tiny])
  have hs : dist z (-pole p.s) ≤ p.s :=
    mem_closedBall.mp (by_contra fun h => hn (subset_closure ⟨mem_ball_zero_iff.mpr hb,h⟩))
  have hp := pow_le_pow_left₀ dist_nonneg hs 2
  have hy := upper_dist z p.capRadius (by linarith only [le_abs_self z.im,hi.1,p.cap_large,p.size])
  exact ⟨by linarith only [upper_sq z p.s,hp],
    by linarith only [hy,(p.pocket_arcs hm).2,hx,p.size]⟩

theorem between_arcs (hx : |z.re| < p.ρ/2) (hy : |z.im| < 4*p.ρ)
    (hl : p.r < dist z (pole p.r)) (hu : p.capRadius < dist z (-pole p.capRadius)) :
    z ∈ p.pocket := by
  have h₁ := lower_dist z p.r (by linarith only [(abs_lt.mp hy).1,p.room,p.size])
  have h₂ := upper_dist z p.capRadius (by linarith only [(abs_lt.mp hy).2,p.cap_large,p.size])
  have h₃ : |z.im| < |z.re| :=
    abs_lt.mpr ⟨by linarith only [hl,h₁],by linarith only [hu,h₂]⟩
  have h₄ := above p.rad hl
  have h₅ := (p.cap_iff z).mp hu
  rcases lt_or_ge 0 z.re with h|h
  · refine Or.inl ⟨h₄,h₅,?_⟩
    rw [shifted_gap,Complex.sub_re,show (pole p.r).re = 0 from rfl,sub_zero]
    rw [abs_of_pos h] at hx h₃
    have he := pow_le_pow_left₀ (abs_nonneg _) h₃.le 2
    rw [sq_abs] at he
    linarith only [he,mul_lt_mul_of_pos_right hx h,mul_le_mul_of_nonneg_right p.inside h.le,
      mul_pos p.size h]
  refine Or.inr (trail_mem ⟨h₄,h₅,?_⟩ ?_)
  · rw [shifted_gap]
    rw [abs_of_nonpos h] at h₃
    have hn : z.re < 0 := by linarith only [h₃,abs_nonneg z.im]
    linarith only [mul_neg_of_pos_of_neg p.length hn,sq_nonneg z.re,sq_nonneg z.im]
  rw [← dist_eq_norm]
  linarith only [h₁,(abs_lt.mp hy).2,hx,p.room,p.outer,p.size]

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
