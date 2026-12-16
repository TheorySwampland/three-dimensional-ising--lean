module

public import UniqueCFT.Lattice.Report.Response.Block.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Calibration of a gain from any multiplicative approximation to
the second moment of the marked letters. This applies to both direct
and conditional window statistics. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {r δ ε g M : ℝ}

theorem Response.Block.relative_gain (hg : 0 < g) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (h : |g^2 * M - 1| ≤ δ) :
    0 < M ∧ ∀ E : ℝ, (1-δ)*M ≤ E → E ≤ (1+δ)*M →
      0 < E ∧ |(Real.sqrt E)⁻¹ / g - 1| ≤ 2*δ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hu : 0 < 1 - δ := by linarith
  have hm : 0 < M := pos_of_mul_pos_right (show 0 < g^2*M by linarith) (sq_nonneg _)
  refine ⟨hm, ?_⟩
  intro E hl hr
  have he := (mul_pos hu hm).trans_le hl
  refine ⟨he, ?_⟩
  have hlow : 1 - δ ≤ Real.sqrt E * g := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt he.le]
    calc
      _ ≤ (1 - δ) * (g^2*M) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by linarith) hu.le
      _ = (1 - δ)*M * g^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
  have hhigh : Real.sqrt E * g ≤ 1 + δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt he.le]
    apply (mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans
    rw [mul_assoc,mul_comm M,sq (1 + δ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hp := hu.trans_le hlow
  rw [div_eq_mul_inv, ← mul_inv, ← one_div, div_sub_one hp.ne',
    abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply le_trans (b := δ)
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have hh : 1/2 ≤ Real.sqrt E * g := by linarith
    linarith only [mul_le_mul_of_nonneg_left hh hd.le]

namespace Protocol

variable (P : Protocol ν p)

theorem second_rate (hr : r < 1/2) (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ W : Allowed P s,
      0 < W.referenceGain n ∧
      |(W.referenceGain n)^2 * W.second n - 1| ≤ C * (n:ℝ)^(-θ) := by
  obtain ⟨θ,hθ,h⟩ := P.window_square
  obtain ⟨C,hc,ht⟩ := h r hr p.test hf
  obtain ⟨_,_,hu⟩ := Response.Block.unit_bound ν p
  have hh : Tendsto (fun n : ℕ => Real.sqrt C * (n:ℝ)^(-(θ/2))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (((tendsto_rpow_neg_atTop (half_pos hθ)).comp tendsto_natCast_atTop_atTop).const_mul
        (Real.sqrt C))
  refine ⟨θ/2,half_pos hθ,3 * Real.sqrt C, by positivity, ?_⟩
  filter_upwards [ht,hu,Response.Block.eventual_margin hr,eventually_gt_atTop 0,
    hh.eventually_le_const one_pos] with n he ha hm hn hd s W
  obtain ⟨hg,hg'⟩ := he s W
  refine ⟨hg,?_⟩
  rw [mul_assoc]
  apply W.second_close hn hm hf (ha s W.pos).1 (by positivity) hd
  rw [mul_pow,Real.sq_sqrt hc.le,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show -(θ/2) * ((2:ℕ):ℝ) = -θ by push_cast; ring]
  exact hg'

theorem second_concentration (hr : r < 1/2) (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ W : Allowed P s, 0 < W.referenceGain n ∧
      |(W.referenceGain n)^2 * W.second n - 1| ≤ δ := by
  obtain ⟨θ,hθ,C,_,h⟩ := P.second_rate hr hf
  have ht : Tendsto (fun n : ℕ => C * (n:ℝ)^(-θ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (((tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop).const_mul C)
  filter_upwards [h, ht.eventually_le_const hd] with n hn he s W
  exact ⟨(hn s W).1,(hn s W).2.trans he⟩

theorem calibration (hr : r < 1/2) (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ W : Allowed P s,
      0 < W.referenceGain n ∧ 0 < W.second n ∧ ∀ E : ℝ,
        (1-δ) * W.second n ≤ E → E ≤ (1+δ) * W.second n →
          0 < E ∧ |(Real.sqrt E)⁻¹ / W.referenceGain n - 1| ≤ ε := by
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := min_le_right _ _
  have hε : 2*δ ≤ ε := by linarith only [show δ ≤ ε/2 from min_le_left _ _]
  refine ⟨δ,hd,by linarith,?_⟩
  filter_upwards [P.second_concentration hr hf hd] with n hn s W
  obtain ⟨hg,hg'⟩ := hn s W
  obtain ⟨hm,h⟩ := Response.Block.relative_gain hg hd hd' hg'
  exact ⟨hg,hm,fun E hl hu => ⟨(h E hl hu).1,(h E hl hu).2.trans hε⟩⟩

end Protocol
end UniqueCFT.Report
end
