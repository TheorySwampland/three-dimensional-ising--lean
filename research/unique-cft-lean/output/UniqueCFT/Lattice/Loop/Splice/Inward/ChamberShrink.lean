module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Chamber
public import UniqueCFT.Entropy.Curve.Inset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Although the two circle inequalities both describe exteriors,
their intersection in this rectangle shrinks strictly toward the
midpoint. Its distance from either supporting circle dominates the
quadratic error of the displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Set Metric Filter
open scoped Topology

variable (p : Track) {k : ℝ}

private theorem move_exterior {r : ℝ} {z c a : ℂ} (hk : k ∈ Ioo 0 1)
    (hr : 0 ≤ r) (hz : r ≤ dist z a) (hc : dist z c ^ 2 < dist c a ^ 2-r^2) :
    r < dist (k • (z-c)+c) a := by
  have h : dist (k • (z-c)+c) a ^ 2-r^2 = k*(dist z a ^ 2-r^2) +
      (1-k)*(dist c a ^ 2-r^2-k*dist z c ^ 2) := by
    simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  rw [← sq_lt_sq₀ hr dist_nonneg,← sub_pos,h]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg hk.1.le (sub_nonneg.mpr (pow_le_pow_left₀ hr hz 2)))
    (mul_pos (sub_pos.mpr hk.2) (sub_pos.mpr
      ((mul_le_of_le_one_left (sq_nonneg _) hk.2.le).trans_lt hc)))

theorem chamber_closed {z : ℂ} (hz : z ∈ closure p.chamber) :
    |z.re| ≤ p.ρ/2 ∧ |z.im| ≤ 4*p.ρ ∧
      p.r-p.ρ ≤ dist z (pole p.r) ∧ p.s ≤ dist z (-pole p.s) := by
  have hc : IsClosed {w : ℂ | |w.re| ≤ p.ρ/2 ∧ |w.im| ≤ 4*p.ρ ∧
      p.r-p.ρ ≤ dist w (pole p.r) ∧ p.s ≤ dist w (-pole p.s)} :=
    (isClosed_le Complex.continuous_re.abs continuous_const).inter
      ((isClosed_le Complex.continuous_im.abs continuous_const).inter
        ((isClosed_le continuous_const (continuous_id'.dist continuous_const)).inter
          (isClosed_le continuous_const (continuous_id'.dist continuous_const))))
  apply closure_minimal _ hc hz
  intro w hw
  exact ⟨hw.1.le,hw.2.1.le,hw.2.2.1.le,hw.2.2.2.le⟩

theorem chamber_shrink (hk : k ∈ Ioo 0 1) (z : ℂ) (hz : z ∈ closure p.chamber) :
    k • (z-p.midpoint)+p.midpoint ∈ p.chamber := by
  obtain ⟨hx,hy,hl,hu⟩ := p.chamber_closed hz
  have hm : dist z p.midpoint ≤ 5*p.ρ := by
    rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re,Complex.sub_im,midpoint,pole]
    dsimp
    rw [sub_zero,sub_neg_eq_add]
    have hd := abs_add_le z.im (p.ρ/2)
    rw [abs_of_pos (half_pos p.size)] at hd
    linarith only [hx,hy,hd]
  have hm' := pow_le_pow_left₀ dist_nonneg hm 2
  simp only [midpoint,pole] at hm'
  have hr := mul_le_mul_of_nonneg_right p.room p.size.le
  have hs := mul_le_mul_of_nonneg_right p.upper p.size.le
  refine ⟨?_,?_,move_exterior hk (by linarith only [p.room,p.size]) hl ?_,
    move_exterior hk (p.rad.le.trans p.upper) hu ?_⟩
  · rw [Complex.add_re,Complex.smul_re,Complex.sub_re,show p.midpoint.re = 0 from rfl,
      sub_zero,add_zero,smul_eq_mul,abs_mul,abs_of_pos hk.1]
    exact (mul_le_mul_of_nonneg_left hx hk.1.le).trans_lt
      (mul_lt_of_lt_one_left (half_pos p.size) hk.2)
  · rw [Complex.add_im,Complex.smul_im,Complex.sub_im,
      show p.midpoint.im = -(p.ρ/2) from rfl,smul_eq_mul,abs_lt]
    obtain ⟨ha,hb⟩ := abs_le.mp hy
    constructor <;> linarith only [mul_le_mul_of_nonneg_left ha hk.1.le,
      mul_le_mul_of_nonneg_left hb hk.1.le,mul_lt_mul_of_pos_right hk.2 p.size]
  · rw [dist_eq_norm p.midpoint,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,midpoint,pole]
    linarith only [hm',hr,sq_pos_of_pos p.size]
  rw [dist_eq_norm p.midpoint,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,midpoint,pole,Complex.neg_re,Complex.neg_im]
  linarith only [hm',hr,hs,sq_pos_of_pos p.size]

theorem chamber_inset : Curve.Inset p.chamber p.midpoint := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with k hk z hz
  rw [show k • z - (k-1) • p.midpoint = k • (z-p.midpoint)+p.midpoint by
    rw [sub_smul,one_smul,smul_sub]; abel]
  exact p.chamber_shrink hk z hz

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
