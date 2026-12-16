module

public import UniqueCFT.Entropy.Loop.Anchor.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The outer, same-sign end of the original circular sweep. In the
local frame the moving disk is exposed on the negative real side.
On the positive real side the local boundary is the outer circle.
The two tangent-ball constraints used by the comparison are global. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Sweep.ArcLoop Sweep.Anchor Real Set Metric

variable {N R r ψ ρ : ℝ} {z : ℂ}

def lowerPoint (L : ℝ) (z : ℂ) : ℂ := ⟨L+z.im,-z.re⟩

theorem lower_norm (L : ℝ) (z : ℂ) : ‖lowerPoint L z‖ = dist z (pole L) := by
  rw [dist_eq_norm,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm,Complex.normSq_apply,lowerPoint,pole,Complex.sub_re,Complex.sub_im]
  ring

theorem lower_frame (N R ψ : ℝ) (hr : 0 < r) (z : ℂ) :
    frame N ((R+2*r) • normal (outerAngle ψ)) (outerAngle ψ) r (-1) z =
      rotation (Circle.exp ψ) (lowerPoint (N*(R+2*r)) z) := by
  rw [show rotation (Circle.exp ψ) (lowerPoint (N*(R+2*r)) z) =
    CapGraph.turn (-ψ) (lowerPoint (N*(R+2*r)) z) by rw [rotation_apply,CapGraph.turn,neg_neg]]
  apply Complex.ext <;> simp only [frame,outerAngle,asComplex,normal,Complex.add_re,Complex.add_im,
    CapGraph.turn_re,CapGraph.turn_im,face,sign_of_pos hr,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,lowerPoint,sin_pi_div_two_sub,cos_pi_div_two_sub,sin_neg,cos_neg] <;> ring

theorem lower_test (hr : 0 < r) (N R ψ : ℝ) (z : ℂ) :
    z ∈ lowerSide N R r ψ ↔
      ∃ t ∈ Icc 0 ψ, dist (lowerPoint (N*(R+2*r)) z) (orbit (N*R+N*r) (-t)) < N*r := by
  change frame N ((R+2*r) • normal (outerAngle ψ)) (outerAngle ψ) r (-1) z ∈
    side (arcWindow N R r ψ) r ↔ _
  rw [side,ite_eq_left hr,arcWindow,Sweep.ArcLoop.mem,lower_frame _ _ _ hr]
  constructor
  · rintro ⟨s,hs,he⟩
    refine ⟨ψ-s,⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩,?_⟩
    rwa [← (rotation (Circle.exp ψ)).dist_map,turn,show ψ + -(ψ-s) = s by ring]
  rintro ⟨s,hs,he⟩
  rw [← (rotation (Circle.exp ψ)).dist_map,turn] at he
  exact ⟨ψ + -s,⟨by linarith only [hs.2],by linarith only [hs.1]⟩,he⟩

theorem lower_zero (N R r : ℝ) (z : ℂ) :
    dist (lowerPoint (N*(R+2*r)) z) (orbit (N*R+N*r) 0) = dist z (pole (N*r)) := by
  rw [←sq_eq_sq₀ dist_nonneg dist_nonneg,dist_eq_norm,dist_eq_norm]
  simp only [Complex.sq_norm,Complex.normSq_apply,lowerPoint,pole,Complex.sub_re,Complex.sub_im,
    orbit_re,orbit_im,sin_zero,cos_zero]
  ring

theorem lower_disk (_hn : 0 < N) (_hR : 0 < R) (hr : 0 < r)
    (hψ : ψ ∈ Icc (π/4) (π/2)) :
    ball (pole (N*r)) (N*r) ⊆ lowerSide N R r ψ := by
  intro z hz
  refine (lower_test hr _ _ _ _).mpr ⟨0,⟨le_rfl,by linarith only [hψ.1,pi_pos]⟩,?_⟩
  rw [neg_zero,lower_zero]
  exact mem_ball.mp hz

theorem lower_outer (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ψ : ℝ) :
    lowerSide N R r ψ ⊆ ball (pole (N*(R+2*r))) (N*(R+2*r)) := by
  intro z hz
  obtain ⟨t,_,ht⟩ := (lower_test hr _ _ _ _).mp hz
  rw [mem_ball,← lower_norm,← dist_zero_right]
  apply (dist_triangle _ (orbit (N*R+N*r) (-t)) _).trans_lt
  rw [dist_zero_right,orbit_norm (by positivity)]
  linarith only [ht]

theorem lower_left (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (hψ : ψ ∈ Icc (π/4) (π/2)) (hz : ‖z‖ ≤ N*r/100) (hx : z.re < 0) :
    z ∈ lowerSide N R r ψ ↔ z ∈ ball (pole (N*r)) (N*r) := by
  refine ⟨fun he => ?_,fun he => lower_disk hn hR hr hψ he⟩
  obtain ⟨t,ht,hd⟩ := (lower_test hr _ _ _ _).mp he
  have hp : 0 < N*R+N*r := by positivity
  have hy : 0 < N*(R+2*r)+z.im := by
    linarith only [hz,(abs_le.mp (Complex.abs_im_le_norm z)).1,mul_pos hn hR,mul_pos hn hr]
  have hl := mul_nonneg (sub_nonneg.mpr (cos_le_one t)) (mul_pos hp hy).le
  have hu := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1
    (by linarith only [ht.2,hψ.2,pi_pos] : t ≤ π)) (mul_pos hp (neg_pos.mpr hx)).le
  rw [mem_ball,← lower_zero N R]
  refine lt_of_le_of_lt ?_ hd
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,dist_eq_norm,dist_eq_norm]
  simp only [Complex.sq_norm,Complex.normSq_apply,lowerPoint,Complex.sub_re,Complex.sub_im,
    orbit_re,orbit_im,sin_zero,cos_zero,sin_neg,cos_neg]
  linarith only [hl,hu,congrArg (fun x => (N*R+N*r)^2*x) (sin_sq_add_cos_sq t)]

theorem lower_right (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (hψ : ψ ∈ Icc (π/4) (π/2)) (hz : ‖z‖ ≤ N*r/100) (hx : 0 ≤ z.re) :
    z ∈ lowerSide N R r ψ ↔ z ∈ ball (pole (N*(R+2*r))) (N*(R+2*r)) := by
  refine ⟨fun he => lower_outer hn hR hr ψ he,fun he => ?_⟩
  let w := lowerPoint (N*(R+2*r)) z
  have hy : N*R+N*r < w.re := by
    change N*R+N*r < N*(R+2*r)+z.im
    linarith only [hz,(abs_le.mp (Complex.abs_im_le_norm z)).1,mul_pos hn hr]
  have hw : 0 < w.re := (by positivity : 0 < N*R+N*r).trans hy
  have ha : -w.arg ∈ Icc (0:ℝ) (π/4) := by
    rcases hx.eq_or_lt with hx|hx
    · rw [Complex.arg_eq_zero_iff.mpr ⟨hw.le,show -z.re = 0 by rw [← hx,neg_zero]⟩,neg_zero]
      exact ⟨le_rfl,by positivity⟩
    refine radial_arg hw (neg_neg_of_pos hx) ?_
    change - -z.re ≤ w.re
    rw [neg_neg]
    linarith only [hz,(le_abs_self z.re).trans (Complex.abs_re_le_norm z),hy,
      mul_pos hn hR,mul_pos hn hr]
  refine (lower_test hr _ _ _ _).mpr ⟨_,⟨ha.1,ha.2.trans hψ.1⟩,?_⟩
  rw [neg_neg,radial_nearest,abs_lt]
  rw [mem_ball,← lower_norm] at he
  exact ⟨by linarith only [hy,(le_abs_self w.re).trans (Complex.abs_re_le_norm w),mul_pos hn hr],
    by linarith only [he]⟩

theorem lower_avoid (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (hρ : 0 < ρ) (θ ψ : ℝ) :
    Disjoint (ball (pole (N*(R+2*r)) + (N*((R+2*r)+ρ)) • asComplex (normal θ)) (N*ρ))
      (lowerSide N R r ψ) := by
  apply Disjoint.mono_right (lower_outer hn hR hr ψ)
  rw [disjoint_ball_ball_iff (by positivity) (by positivity),dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  have he : ‖asComplex (normal θ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply]
    simpa only [asComplex,normal,sq,one_mul] using sin_sq_add_cos_sq θ
  rw [he,mul_one]
  exact le_of_eq (by ring)

end UniqueCFT.Entropy.Repair
end
