module

public import UniqueCFT.Geometry.Repair.Angle
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The small-circle coordinates are injective away from the common
anchor. The determinant controls the full factor N² β² uniformly
on the rectangle used to compare the physical sweeps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairArc

open Set Real

def rectangle (β : ℝ) := Icc (1/2:ℝ) 2 ×ˢ Icc (β/2) (24*β)

def arcChart (N : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (N*p.1*sin p.2,N*p.1*(cos p.2-1))

def arcDifferential (N : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![N*sin p.2,N*p.1*cos p.2;N*(cos p.2-1),-(N*p.1)*sin p.2]).toContinuousLinearMap

theorem arcChart_deriv (N : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (arcChart N) (arcDifferential N p) p := by
  unfold arcDifferential
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert!
    HasFDerivAt.prodMk (𝕜 := ℝ)
      ((hasFDerivAt_fst.const_mul N).mul ((hasDerivAt_sin p.2).comp_hasFDerivAt p
        hasFDerivAt_snd))
      ((hasFDerivAt_fst.const_mul N).mul (((hasDerivAt_cos p.2).comp_hasFDerivAt p
        hasFDerivAt_snd).sub_const 1)) using 2 <;>
    simp [smul_smul,add_comm,mul_comm,neg_mul,smul_neg,neg_smul _ (ContinuousLinearMap.snd ℝ ℝ ℝ)]

theorem arcChart_det (N : ℝ) (p : ℝ × ℝ) :
    (arcDifferential N p).det = N^2*p.1*(cos p.2 - 1) := by
  unfold arcDifferential
  simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  linear_combination -(N^2*p.1) * sin_sq_add_cos_sq p.2

variable {N β t : ℝ} (hN : 0 < N) (hb : β ∈ Ioc (0:ℝ) (1/100))

include hb in
theorem rectangle_angle (ht : t ∈ Icc (β/2) (24*β)) : t ∈ Ioc (0:ℝ) 1 :=
  ⟨by linarith only [hb.1,ht.1],by linarith only [hb.2,ht.2]⟩

include hb in
theorem height_lower (ht : t ∈ Icc (β/2) (24*β)) : β^2 ≤ 32*(1 - cos t) := by
  have hu := rectangle_angle hb ht
  have hn := pow_le_one₀ hu.1.le hu.2 (n := 2)
  have h₁ : β/4 ≤ sin t := by
    linarith only [sin_ge_sub_cube hu.1.le,mul_le_mul_of_nonneg_left hn hu.1.le,ht.1,hb.1]
  have h₂ := pow_le_pow_left₀ (by linarith only [hb.1] : 0 ≤ β/4) h₁ 2
  linarith only [h₂,sin_sq_add_cos_sq t,sq_nonneg (1 - cos t)]

include hb in
theorem arcChart_lower (N : ℝ) {p : ℝ × ℝ} (hp : p ∈ rectangle β) :
    N^2*β^2 ≤ 64 * |(arcDifferential N p).det| := by
  have hs : 1/2 ≤ p.1 := hp.1.1
  have hh : β^2 ≤ 32*(1 - cos p.2) := height_lower hb hp.2
  have hg := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (cos_le_one p.2))
  rw [arcChart_det]
  exact (mul_le_mul_of_nonneg_left
    (show β^2 ≤ 64*(p.1*(1-cos p.2)) by linarith only [hh,hg]) (sq_nonneg N)).trans
      (by linarith only [neg_le_abs (N^2*p.1*(cos p.2-1))])

private theorem circle_eq (N : ℝ) (p : ℝ × ℝ) :
    (arcChart N p).1^2 + (arcChart N p).2^2 =
      -2*N*p.1*(arcChart N p).2 := by
  simp only [arcChart]
  linear_combination N^2*p.1^2 * sin_sq_add_cos_sq p.2

include hN hb in
theorem arcChart_inj : InjOn (arcChart N) (rectangle β) := by
  intro p hp q hq he
  have hs : 0 < p.1 := (by norm_num : (0:ℝ)<1/2).trans_le hp.1.1
  have hv : (arcChart N p).2 < 0 := by
    apply mul_neg_of_pos_of_neg (mul_pos hN hs)
    linarith only [height_lower hb hp.2,pow_pos hb.1 2]
  have hl := circle_eq N q
  rw [← he,circle_eq] at hl
  have hr : p.1 = q.1 :=
    mul_left_cancel₀ (by positivity : -2*N ≠ 0) (mul_right_cancel₀ hv.ne hl)
  have hz : sin p.2 = sin q.2 := by
    have hx : N*p.1*sin p.2 = N*q.1*sin q.2 := congrArg Prod.fst he
    rw [← hr] at hx
    exact mul_left_cancel₀ (mul_pos hN hs).ne' hx
  have hw {t : ℝ} (ht : t ∈ Icc (β/2) (24*β)) : t ∈ Icc (-(π/2)) (π/2) :=
    ⟨by linarith only [(rectangle_angle hb ht).1,pi_gt_three],
     by linarith only [(rectangle_angle hb ht).2,pi_gt_three]⟩
  exact Prod.ext hr (strictMonoOn_sin.injOn (hw hp.2) (hw hq.2) hz)

end UniqueCFT.Geometry.RepairArc
end
