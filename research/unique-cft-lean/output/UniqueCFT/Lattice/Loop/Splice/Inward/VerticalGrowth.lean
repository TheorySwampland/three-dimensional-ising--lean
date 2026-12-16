module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalLine
public import UniqueCFT.Lattice.Loop.Splice.Inward.ChamberShrink
public import UniqueCFT.Lattice.Collar.Levels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A slight contraction of the whole vertical opening makes both
tangent pads and the flared room grow. The original contact is
measured around the fixed midpoint of its two supporting arcs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Curve Geometry.Collar.Band

def factor (p : Track) (q : ℝ) := (64*p.ρ+q)⁻¹

def dilation (p : Track) (k : ℝ) (z : ℂ) := k • (z-p.midpoint)+p.midpoint

variable {p : Track} {q w k : ℝ} {z : ℂ} {j : Bool}

theorem dilation_re (p : Track) (k : ℝ) (z : ℂ) : (dilation p k z).re = k*z.re := by
  simp [dilation,midpoint,pole]

theorem dilation_im (p : Track) (k : ℝ) (z : ℂ) :
    (dilation p k z).im + p.ρ/2 = k*(z.im+p.ρ/2) := by
  simp only [dilation,midpoint,pole,Complex.add_im,Complex.smul_im,Complex.sub_im,smul_eq_mul]
  ring

theorem factor_pos (p : Track) (hq : 0 < q) : 0 < factor p q :=
  inv_pos.mpr (add_pos (mul_pos (by norm_num) p.size) hq)

theorem factor_eq (p : Track) (hq : 0 < q) (hw : q < w) :
    factor p q / factor p w = (64*p.ρ+w)/(64*p.ρ+q) := by
  have hh := p.size
  have ht := hq.trans hw
  unfold factor
  field_simp

theorem factor_gt (p : Track) (hq : 0 < q) (hw : q < w) :
    1 < factor p q / factor p w := by
  rw [factor_eq p hq hw,one_lt_div (add_pos (mul_pos (by norm_num) p.size) hq)]
  linarith only [hw]

theorem factor_balance (p : Track) (hq : 0 < q) (hw : q < w) :
    (factor p q / factor p w)*(64*p.ρ+q) = 64*p.ρ+w := by
  rw [factor_eq p hq hw,div_mul_cancel₀ _ (add_pos (mul_pos (by norm_num) p.size) hq).ne']

theorem core_moves (hk : 1 < k) (hb : k*(64*p.ρ+q) = 64*p.ρ+w)
    (hz : z ∈ closure (core p q)) : dilation p k z ∈ core p w := by
  have hp := zero_lt_one.trans hk
  have hi := mul_lt_mul_of_pos_right hk p.size
  have hx : |z.re| ≤ 10*p.ρ+q := by
    apply closure_minimal _ (isClosed_le Complex.continuous_re.abs continuous_const) hz
    exact fun _ hw => hw.1.le
  have hy : |z.im+p.ρ/2| ≤ max (p.ρ/2+q) (p.ρ/4+q/2+64*|z.re|) := by
    apply closure_minimal _ (isClosed_le (Complex.continuous_im.add continuous_const).abs
      (continuous_const.max (continuous_const.add
        (continuous_const.mul Complex.continuous_re.abs)))) hz
    exact fun _ hh => hh.2.le
  rw [core,mem_ofPred_eq,dilation_re,dilation_im,abs_mul,abs_mul,abs_of_pos hp]
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left hx hp.le,hi,hb],?_⟩
  rcases le_max_iff.mp hy with hy|hy
  · exact lt_max_of_lt_left (by linarith only [mul_le_mul_of_nonneg_left hy hp.le,hi,hb])
  exact lt_max_of_lt_right (by linarith only [mul_le_mul_of_nonneg_left hy hp.le,hi,hb])

theorem pad_moves (hk : 1 < k) (hb : k*(64*p.ρ+q) = 64*p.ρ+w)
    (hz : z ∈ closure (pad p q j)) : dilation p k z ∈ pad p w j := by
  have hp := zero_lt_one.trans hk
  have hi := mul_lt_mul_of_pos_right hk p.size
  have hd := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  have he : dist (dilation p k (center p q j)) (center p w j) =
      p.ρ/2 + w - k*(p.ρ/2+q) := by
    apply (sq_eq_sq₀ dist_nonneg (by linarith only [hi,hb])).mp
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
    cases j <;> simp only [dilation,center,midpoint,pole,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
      Bool.false_eq_true,↓reduceIte] <;> ring
  have hu : dist (dilation p k z) (dilation p k (center p q j)) ≤ k*q := by
    rw [dilation,dilation,dist_add_right,dist_smul₀,Real.norm_of_nonneg hp.le,dist_sub_right]
    exact mul_le_mul_of_nonneg_left hd hp.le
  exact mem_ball.mpr ((dist_triangle _ (dilation p k (center p q j)) _).trans_lt
    (by linarith only [hu,he,hi]))

theorem joint_moves (hk : 1 < k) (hb : k*(64*p.ρ+q) = 64*p.ρ+w)
    (hz : z ∈ closure (joint p q)) : dilation p k z ∈ joint p w := by
  rw [joint,closure_union] at hz
  exact hz.imp (pad_moves hk hb) (pad_moves hk hb)

theorem room_moves (hk : 1 < k) (hb : k*(64*p.ρ+q) = 64*p.ρ+w)
    (hz : z ∈ closure (room p q)) : dilation p k z ∈ room p w := by
  rw [room,closure_union] at hz
  exact hz.imp (core_moves hk hb) (joint_moves hk hb)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
