module

public import UniqueCFT.Entropy.Loop.TorqueCone
public import UniqueCFT.Entropy.Repair.Tie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Sheared coordinates for a straight terminal arm. The transverse
offset is measured horizontally. Either sign of the vertical coordinate
uses the same panel estimate and the same orientation law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set MeasureTheory Filter TwoSided Panel

structure Arm where
  sign : ℝ
  unit : sign = 1 ∨ sign = -1
  start : ℝ
  base : ℝ
  slope : ℝ

namespace Arm

variable (b : Arm) {L : ℝ} {z : ℂ}

def u (z : ℂ) := b.sign*z.im - b.start
def v (z : ℂ) := z.re - b.base - b.slope*b.u z
def K := 2 + |b.slope|

theorem u_measurable : Measurable b.u :=
  (Complex.measurable_im.const_mul _).sub_const _

theorem v_measurable : Measurable b.v :=
  (Complex.measurable_re.sub_const _).sub (b.u_measurable.const_mul _)

theorem K_one : 1 ≤ b.K := by
  rw [K]
  linarith only [abs_nonneg b.slope]

theorem abs_sign : |b.sign| = 1 := by
  rcases b.unit with h | h <;> simp [h]

theorem sign_sq : b.sign*b.sign = 1 := by
  rcases b.unit with h | h <;> simp [h]

theorem u_abs (z w : ℂ) : |b.u z-b.u w| = |z.im-w.im| := by
  rw [u,u,sub_sub_sub_cancel_right,←mul_sub,abs_mul,b.abs_sign,one_mul]

def tip (s t : ℝ) := Complex.mk (b.base + b.slope*s + t) (b.sign*(s+b.start))

theorem tip_u (s t : ℝ) : b.u (b.tip s t) = s := by
  rw [u,tip]
  change b.sign*(b.sign*(s+b.start))-b.start = s
  rw [←mul_assoc,b.sign_sq,one_mul,add_sub_cancel_right]

theorem tip_v (s t : ℝ) : b.v (b.tip s t) = t := by
  rw [v,b.tip_u,tip]
  change b.base + b.slope*s+t-b.base-b.slope*s = t
  ring

theorem along (z w : ℂ) : |b.u z-b.u w| ≤ ‖z-w‖ := by
  rw [b.u_abs,←Complex.sub_im]
  exact Complex.abs_im_le_norm _

theorem across (z w : ℂ) : |b.v z-b.v w| ≤ b.K*‖z-w‖ := by
  have he : b.v z-b.v w = (z-w).re - b.slope*(b.u z-b.u w) := by
    rw [v,v,Complex.sub_re]
    ring
  rw [he]
  apply (_root_.abs_sub _ _).trans
  rw [abs_mul,K]
  linarith only [Complex.abs_re_le_norm (z-w),
    mul_le_mul_of_nonneg_left (b.along z w) (abs_nonneg b.slope),norm_nonneg (z-w)]

theorem close (z w : ℂ) :
    ‖z-w‖ ≤ b.K*(|b.u z-b.u w|+|b.v z-b.v w|) := by
  refine (Complex.norm_le_abs_re_add_abs_im (z-w)).trans ?_
  have he : (z-w).re = b.v z-b.v w + b.slope*(b.u z-b.u w) := by
    rw [v,v,Complex.sub_re]; ring
  rw [he,Complex.sub_im,←b.u_abs]
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  rw [abs_mul,K]
  linarith only [abs_nonneg (b.u z-b.u w),abs_nonneg (b.v z-b.v w),
    mul_nonneg (abs_nonneg b.slope) (abs_nonneg (b.v z-b.v w))]

def chart : Chart b.K where
  x := b.u
  y := b.v
  mark := b.tip
  x_measurable := b.u_measurable
  y_measurable := b.v_measurable
  x_bound z w := (b.along z w).trans (le_mul_of_one_le_left (norm_nonneg _) b.K_one)
  y_bound := b.across
  close z s t := by simpa only [b.tip_u,b.tip_v] using b.close z (b.tip s t)
  constant := b.K_one

def sector (L : ℝ) := b.chart.sector L
def time (z : ℂ) := -(b.v z/b.u z)

theorem measurable_time : Measurable b.time := (b.v_measurable.div b.u_measurable).neg

theorem slope_mem (hz : z ∈ b.sector L) : b.v z/b.u z ∈ Ioo 0 1 :=
  ⟨div_pos hz.2.2.1 hz.1,(div_lt_one hz.1).mpr hz.2.2.2⟩

theorem untied (L : ℝ) : Untied (b.sector L) b.time := by
  filter_upwards [ae_restrict_mem (b.chart.sector_window L).measurable] with z hz
  let t := b.v z/b.u z
  have he := ae_avoid_line z 1 (-(t+b.slope)*b.sign)
    (b.base-(t+b.slope)*b.start) (Or.inl one_ne_zero)
  filter_upwards [he] with a ha i hi hw
  intro hh
  apply ha i hi
  let w := z + rotation a (embed i)
  have ht : b.v w/b.u w = t := neg_injective hh
  have hh' := (div_eq_iff (show b.u w ≠ 0 from (show 0 < b.u w from hw.1).ne')).mp ht
  change 1*w.re + -(t+b.slope)*b.sign*w.im = _
  unfold v u at hh'
  linarith only [hh']

theorem sandwiched {A B : Set ℂ} (hz : z ∈ b.sector L)
    (ha : ∀ w, 0 < b.u w → b.u w < L → b.v z/b.u z * b.u w < b.v w → w ∈ A)
    (hb : ∀ w ∈ B, 0 < b.u w → b.u w < L ∧ b.v z/b.u z * b.u w < b.v w) :
    Sandwiched (b.sector L) (b.chart.stage L) (b.chart.room L) b.time z A B := by
  obtain ⟨ht,ht'⟩ := b.slope_mem hz
  constructor
  · intro w hw
    rcases hw with ⟨hw,hn⟩ | ⟨hw,hh⟩
    · refine ha w hw.1 hw.2.1 ((mul_lt_of_lt_one_left hw.1 ht').trans_le ?_)
      exact le_of_not_gt fun h => hn ⟨hw.1,hw.2.1,hw.2.2.1,h⟩
    refine ha w hw.1 hw.2.1 ?_
    exact (lt_div_iff₀ hw.1).mp (neg_lt_neg_iff.mp hh)
  intro w hw hw'
  rcases hw with ⟨hw,hn⟩ | ⟨hw,hh⟩
  · obtain ⟨hx,hy⟩ := hb w hw' hw.1
    exact hn ⟨hw.1,hx,(mul_pos ht hw.1).trans hy,hw.2.2.2⟩
  have hh' : b.v w/b.u w < b.v z/b.u z := by
    simpa only [Pi.neg_apply,time,neg_neg] using hh
  exact ((div_lt_iff₀ hw.1).mp hh').not_gt (hb w hw' hw.1).2

end Arm
end UniqueCFT.Entropy.Sweep.Flux
end
