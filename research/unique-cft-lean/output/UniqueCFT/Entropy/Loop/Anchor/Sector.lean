module

public import UniqueCFT.Entropy.Loop.Anchor.Coordinate
public import UniqueCFT.Entropy.Repair.CapFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The end of a circular sweep as seen from its moving disk.
The nearest center is the final one on the exposed side. On the
other side it is the radial projection onto the circular orbit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open Set Real MeasureTheory Geometry ArcLoop

def radialPoint (u : ℝ) (w : ℂ) : ℂ := ⟨u-w.im,-w.re⟩

theorem radial_norm (u : ℝ) (w : ℂ) : ‖radialPoint u w‖ = dist (-w) (pole u) := by
  rw [dist_eq_norm,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm,Complex.normSq_apply,radialPoint,pole,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im]
  ring

variable {N r R ψ t : ℝ} {w : ℂ}

theorem radial_frame (N R ψ : ℝ) (hr : 0 < r) (w : ℂ) :
    Repair.frame N (R • normal (Repair.outerAngle ψ)) (Repair.innerAngle ψ) r 1 w =
      rotation (Circle.exp ψ) (radialPoint (N*R) w) := by
  rw [show rotation (Circle.exp ψ) (radialPoint (N*R) w) =
    CapGraph.turn (-ψ) (radialPoint (N*R) w) by rw [rotation_apply,CapGraph.turn,neg_neg]]
  apply Complex.ext <;> simp only [Repair.frame,Repair.innerAngle,Repair.outerAngle,
    asComplex,normal,Complex.add_re,Complex.add_im,CapGraph.turn_re,CapGraph.turn_im,Repair.face,
    sign_of_pos hr,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,radialPoint,sin_sub_pi,cos_sub_pi,
    sin_pi_div_two_sub,cos_pi_div_two_sub,sin_neg,cos_neg] <;> ring

theorem radial_test (hr : 0 < r) (N R ψ : ℝ) (w : ℂ) :
    w ∈ Repair.upperSide N R r ψ ↔
      ∃ t ∈ Icc 0 ψ, dist (radialPoint (N*R) w) (orbit (N*R+N*r) (-t)) < N*r := by
  change Repair.frame N (R • normal (Repair.outerAngle ψ)) (Repair.innerAngle ψ) r 1 w ∈
    Repair.side (Repair.arcWindow N R r ψ) r ↔ _
  rw [Repair.side,ite_eq_left hr,Repair.arcWindow,ArcLoop.mem,radial_frame _ _ _ hr]
  constructor
  · rintro ⟨s,hs,he⟩
    refine ⟨ψ-s,⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩,?_⟩
    rwa [← (rotation (Circle.exp ψ)).dist_map,turn,show ψ + -(ψ-s) = s by ring]
  rintro ⟨s,hs,he⟩
  rw [← (rotation (Circle.exp ψ)).dist_map,turn] at he
  exact ⟨ψ + -s,⟨by linarith only [hs.2],by linarith only [hs.1]⟩,he⟩

theorem radial_zero (R r : ℝ) (w : ℂ) :
    dist (radialPoint R w) (orbit (R+r) 0) = dist w (pole r) := by
  rw [←sq_eq_sq₀ dist_nonneg dist_nonneg,dist_eq_norm,dist_eq_norm]
  simp only [Complex.sq_norm,Complex.normSq_apply,radialPoint,pole,Complex.sub_re,Complex.sub_im,
    orbit_re,orbit_im,sin_zero,cos_zero]
  ring

theorem radial_left (hR : 0 < R) (hr : 0 < r) (hw : w.re < 0)
    (hv : w.im < R) (ht : t ∈ Icc 0 π) :
    dist w (pole r) ≤ dist (radialPoint R w) (orbit (R+r) (-t)) := by
  have hd := add_pos hR hr
  have hl := mul_nonneg (sub_nonneg.mpr (cos_le_one t)) (mul_pos hd (sub_pos.mpr hv)).le
  have hu := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2) (mul_pos hd (neg_pos.mpr hw)).le
  rw [←sq_le_sq₀ dist_nonneg dist_nonneg,dist_eq_norm,dist_eq_norm]
  simp only [Complex.sq_norm,Complex.normSq_apply,radialPoint,pole,Complex.sub_re,Complex.sub_im,
    orbit_re,orbit_im,sin_neg,cos_neg]
  linarith only [hl,hu,congrArg (fun x => (R+r)^2*x) (sin_sq_add_cos_sq t)]

theorem radial_arg {p : ℂ} (hp : 0 < p.re) (hi : p.im < 0) (hx : -p.im ≤ p.re) :
    -p.arg ∈ Icc (0:ℝ) (π/4) := by
  have h₀ := Complex.arg_neg_iff.mpr hi
  have hh := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have he := arctan_tan hh.1 hh.2
  rw [Complex.tan_arg] at he
  refine ⟨(neg_pos.mpr h₀).le,?_⟩
  rw [← he,← arctan_neg,← arctan_one,arctan_le_arctan_iff,← neg_div,div_le_iff₀ hp,one_mul]
  exact hx

theorem radial_nearest (p : ℂ) (d : ℝ) : dist p (orbit d p.arg) = |‖p‖-d| := by
  have he : orbit ‖p‖ p.arg = p := by
    rw [orbit,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]
  have hw : p - orbit d p.arg = ((‖p‖:ℝ)-d : ℝ) * (Circle.exp p.arg : ℂ) := by
    conv_lhs => lhs; rw [← he]
    rw [orbit,orbit,Complex.ofReal_sub,sub_mul]
  rw [dist_eq_norm,hw,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem radial_right (hR : 0 < R) (hr : 0 < r) (hw : 0 < w.re) (hv : w.re ≤ R - w.im)
    (hu : w.re - w.im < 2*r) (hψ : π/4 ≤ ψ) :
    (∃ t ∈ Icc 0 ψ, dist (radialPoint R w) (orbit (R+r) (-t)) < r) ↔
      R < dist (-w) (pole R) := by
  rw [← radial_norm]
  constructor
  · rintro ⟨t,_,ht⟩
    have he := dist_triangle_right (orbit (R+r) (-t)) (0 : ℂ) (radialPoint R w)
    rw [dist_zero_right,orbit_norm (add_pos hR hr),dist_comm _ (radialPoint R w),
      dist_zero_left] at he
    linarith only [ht,he]
  have ha := radial_arg (p := radialPoint R w) (hw.trans_le hv) (neg_neg_of_pos hw)
    (by change - -w.re ≤ _; rw [neg_neg]; exact hv)
  intro he
  refine ⟨_,⟨ha.1,ha.2.trans hψ⟩,?_⟩
  rw [neg_neg,radial_nearest,abs_lt]
  have hn := Complex.norm_le_abs_re_add_abs_im (radialPoint R w)
  simp only [radialPoint,abs_neg,abs_of_pos hw,abs_of_pos (hw.trans_le hv)] at hn
  change ‖radialPoint R w‖ ≤ R - w.im + w.re at hn
  exact ⟨by linarith only [he],by linarith only [hu,hn]⟩

end UniqueCFT.Entropy.Sweep.Anchor
end
