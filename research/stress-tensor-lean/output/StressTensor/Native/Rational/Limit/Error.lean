module

public import StressTensor.Native.Rational.Limit.Stage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passage from a finite rotated comparison to a fixed relative
width. Taking eight powers of the cutoff pays for the three powers
of inverse window volume with one power of width left over. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Rational.Limit

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine StressTensor.Native.Fourier
open scoped Topology

variable {ν : CriticalState} {A : Tensor} {ε η κ δ : ℝ}

private theorem tail {M : ℝ} (hd : 0 < δ) (hm : δ^(-(1/2:ℝ)) ≤ M) :
    (δ⁻¹)^3 * M^(-((8 : ℕ):ℝ)) ≤ δ := by
  have ht := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd _) hm
    (neg_nonpos.mpr (Nat.cast_nonneg 8))
  rw [← Real.rpow_mul hd.le,
    show (-(1/2:ℝ)) * -((8:ℕ):ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast] at ht
  refine (mul_le_mul_of_nonneg_left ht (show 0 ≤ (δ⁻¹)^3 by positivity)).trans_eq ?_
  field_simp

theorem error_bound (he : 0 < ε) (hk : 0 < κ)
    (h : Rotated.CutComparison ν (Bump.φ 1) A ε η κ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ (d : Cut.Stage) (M : ℕ), d.M = (M:ℝ) → d.δ < c → d.δ^(-(1/2:ℝ)) < d.M →
      ∀ (F : ∀ n, Rotated.Frame (d.s n)) (z : ℝ → NormalizationFactor)
        (f : UnitTest) (u v : ℝ),
      Tendsto (ordinary d ν z A f) atTop (𝓝 u) →
      Tendsto (rotated d ν z A f M F) atTop (𝓝 v) →
      |u-v| ≤ C * (d.δ^η + d.δ) := by
  obtain ⟨C, c, hC, hc, hs⟩ := h 8
  refine ⟨C, c, hC, hc, fun d M hM hd hm F z f u v hu hv => ?_⟩
  have hM' : 4 ≤ M := by
    have h₀ := d.cutoff
    rw [hM] at h₀
    exact_mod_cast h₀
  have hw : Tendsto (fun n => (d.s n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp d.wide
  have hr := d.ratio.inv₀ d.positive.ne'
  simp only [inv_div] at hr
  have hg : ∀ᶠ n in atTop, d.R n / d.s n ≤ (d.s n : ℝ)^ε :=
    (hr.eventually_le_const (lt_add_one _)).and
      (((tendsto_rpow_atTop he).comp hw).eventually (eventually_ge_atTop (d.δ⁻¹+1)))
      |>.mono fun _ h => h.1.trans h.2
  have ht := (((d.ratio.rpow_const (p := η) (Or.inl d.positive.ne')).add
    ((hr.pow 7).mul ((tendsto_rpow_neg_atTop hk).comp hw))).add
      ((hr.pow 3).mul_const ((M:ℝ)^(-((8:ℕ):ℝ))))).const_mul C
  rw [mul_zero, add_zero] at ht
  rw [abs_sub_comm]
  refine (le_of_tendsto_of_tendsto (hv.sub hu).abs ht ?_).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (tail d.positive (hm.le.trans_eq hM))) hC)
  filter_upwards [d.wide.eventually hs, d.fits, d.odd, hg, d.ratio.eventually_le_const hd]
    with n hn hfit hodd hg' hd'
  obtain ⟨T, hT, hG⟩ := sensor_outside d z false f n
  have hR := d.pos n
  have hsmall : 64 * (d.s n : ℝ) ≤ d.R n := by
    linarith only [hfit, mul_le_mul_of_nonneg_left d.cutoff (Nat.cast_nonneg (d.s n) (α := ℝ))]
  rw [hM] at hfit
  simp only [ordinary, rotated, hM]
  exact (hn _ hodd hsmall hg' hd' M hM' hfit (F n) T hT _ hG).trans
    (mul_le_of_le_one_right (by positivity) (sensor_size d ν z false f n))

end StressTensor.Native.Rational.Limit
end
