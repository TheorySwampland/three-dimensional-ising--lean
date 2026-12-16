module

public import UniqueCFT.Lattice.Report.Restart.Power
public import UniqueCFT.Lattice.Report.Speed.Measured
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The calibrated gain uses the unconditional second moment of the
actual letter table. Its quotient by the physical gain varies by a
vanishing multiple of the distance between the incoming marks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTModel.Ising3D Filter Real
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D ε r : ℝ} {W V : Allowed P s}

private theorem denominator {x : ℝ} (hx : 1/2 ≤ x) : 1/2 ≤ sqrt x :=
  (le_sqrt (by norm_num) (by linarith only [hx])).mpr (by linarith only [hx])

private theorem inv_sqrt_bound {x : ℝ} (hx : 1/2 ≤ x) : |(sqrt x)⁻¹| ≤ 2 := by
  have hp : 0 < sqrt x := by linarith only [denominator hx]
  rw [abs_of_pos (inv_pos.mpr hp),← one_div,div_le_iff₀ hp]
  linarith only [denominator hx]

private theorem inv_sqrt_change {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |(sqrt x)⁻¹ - (sqrt y)⁻¹| ≤ 4 * |x-y| := by
  have ha := denominator hx
  have hb := denominator hy
  have hp : 0 < sqrt x := by linarith only [ha]
  have hq : 0 < sqrt y := by linarith only [hb]
  have h : 1 ≤ sqrt x + sqrt y := by linarith only [ha,hb]
  have hv : |sqrt y - sqrt x| ≤ |x-y| := by
    calc
      _ ≤ |sqrt y - sqrt x| * (sqrt x + sqrt y) := le_mul_of_one_le_right (abs_nonneg _) h
      _ = |x-y| := by
        rw [← abs_of_pos (add_pos hp hq),← abs_mul,abs_sub_comm x y]
        have hx' : 0 ≤ x := by linarith only [hx]
        have hy' : 0 ≤ y := by linarith only [hy]
        exact congrArg abs (by linarith only [sq_sqrt hx',sq_sqrt hy'])
  rw [inv_sub_inv hp.ne' hq.ne',abs_div,abs_of_pos (mul_pos hp hq),div_le_iff₀ (mul_pos hp hq)]
  have hh := mul_le_mul ha hb (by norm_num) hp.le
  linarith only [hv,mul_le_mul_of_nonneg_right hh (abs_nonneg (x-y))]

def relative (W : Allowed P s) (n : ℕ) := (sqrt (strengthSq W n))⁻¹

theorem relative_eq (W : Allowed P s) (hp : 0 < W.referenceGain n) :
    relative W n * W.referenceGain n = W.secondGain n := by
  rw [relative,strengthSq,sqrt_mul (sq_nonneg _),sqrt_sq hp.le,mul_inv]
  rw [mul_right_comm,inv_mul_cancel₀ hp.ne',one_mul]
  rfl

theorem eventually_relative (P : Protocol ν p) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) (he : 0 < ε) :
    ∀ᶠ n in atTop, (∀ {s} (W : Allowed P s), 0 < W.referenceGain n ∧ |relative W n| ≤ 2) ∧
      ∀ {s : ℕ} {W V : Allowed P s} {D : ℝ}, Close W V D → 0 < D →
        |relative W n-relative V n| ≤ ε * D := by
  filter_upwards [stable_strength P hr hf,eventually_power P hr hf
    (show 0 < ε/4 by positivity)] with n hs hn
  refine ⟨fun W => ⟨(hs W).1,inv_sqrt_bound (hs W).2.1⟩,?_⟩
  intro s W V D h hd
  exact (inv_sqrt_change (hs W).2.1 (hs V).2.1).trans
    ((mul_le_mul_of_nonneg_left (hn h hd) (by norm_num : 0 ≤ (4:ℝ))).trans_eq (by ring))

theorem eventually_secondGain (P : Protocol ν p) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ {s : ℕ} {W V : Allowed P s} {D : ℝ},
      Close W V D → 0 < D → |W.secondGain n - V.secondGain n| ≤ B*n*D := by
  obtain ⟨c,C,hc,hC,h⟩ := P.reference_bounds
  have hk := P.magnetic.positive
  have hm := P.menu.nonzero
  refine ⟨C + 2*C*(P.K/P.menu.low),by positivity,?_⟩
  filter_upwards [eventually_relative P hr hf zero_lt_one,h] with n hl hu
  intro s W V D hd hD
  have hw := (hl.1 W).1
  have hv := (hl.1 V).1
  have h₁ := hd.reference_dist hD hv (hu s V).2
  have h₂ := hl.2 hd hD
  rw [← relative_eq W hw,← relative_eq V hv]
  apply (abs_sub_le _ (relative V n * W.referenceGain n) _).trans
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos hw]
  exact (add_le_add (mul_le_mul h₂ (hu s W).2 hw.le (by positivity))
    (mul_le_mul (hl.1 V).2 h₁ (abs_nonneg _) zero_le_two)).trans_eq (by ring)

end UniqueCFT.Report.Restart
end
