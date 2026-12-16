module

public import UniqueCFT.Geometry.Kelvin.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! In normalized coordinates a small interior disk fits above the
parabolic bottom of the bridge. In the two transverse cuts the bridge
has a positive clearance from both horizontal sides of the arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Filter Metric
open scoped Topology

structure Guard (B : Set ℂ) (r δ : ℝ) : Prop where
  pos : 0 < r
  gap : 0 < δ
  disk : ∀ ⦃z : ℂ⦄, ‖z+(r:ℂ)*Complex.I‖ < r →
    z ∈ B ∧ -2*r+z.re^2/(20*r) < z.im
  below : ∀ ⦃z : ℂ⦄, ‖z‖ ≤ 5*r → z ∈ B → z.im < 0
  bottom : ∀ ⦃z : ℂ⦄, ‖z‖ ≤ 5*r → z.im ≤ -2*r+z.re^2/(20*r) → z ∈ B
  margin : ∀ ⦃z : ℂ⦄, z ∈ B → ‖z‖ ≤ 5*r → 5*r/4 ≤ |z.re| → |z.re| ≤ 3*r/2 →
    -2*r+z.re^2/(20*r) < z.im → 4*δ ≤ -z.im ∧ 4*δ ≤ z.im+2*r

variable {B : Set ℂ} {z : ℂ} {r K : ℝ}

private theorem tangent_disk (hr : 0 < r) (hk : 0 < K) (hs : 2*K*r < 1)
    (h : ‖z+(r:ℂ)*Complex.I‖ < r) :
    ‖z‖ ≤ 5*r ∧ z.im < -K*‖z‖^2 ∧ -2*r+z.re^2/(20*r) < z.im := by
  have hn := norm_sub_le (z+(r:ℂ)*Complex.I) ((r:ℂ)*Complex.I)
  rw [add_sub_cancel_right,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg hr.le] at hn
  have hd := (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr h
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re] at hd
  have hh : ‖z‖^2 < -2*r*z.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    linarith only [hd]
  have hy : z.im < 0 := by
    by_contra! h'
    linarith only [hh,sq_nonneg ‖z‖,mul_nonneg hr.le h']
  refine ⟨by linarith only [hn,h,hr],?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left hh hk,mul_lt_mul_of_neg_right hs hy]
  have hl : 0 < z.im+2*r := by
    by_contra! h'
    linarith only [hd,mul_nonneg_of_nonpos_of_nonpos hy.le h',sq_nonneg z.re]
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity : 0 < 20*r)]
  linarith only [hd,sq_nonneg (z.im+2*r),mul_pos hr hl]

theorem ConvexAt.guard (h : ConvexAt B 0 Complex.I) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ δ : ℝ, Guard B r δ := by
  obtain ⟨k,K,hk,hK,hb⟩ := h.bounds
  have hk' := hk.trans_le hK
  simp only [sub_zero,dot_I] at hb
  obtain ⟨d,hd,hi⟩ := Metric.eventually_nhds_iff.mp hb
  have hr₀ : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := hr₀.const_mul (100*K)
  have ht := hr₀.const_mul 5
  rw [mul_zero] at hs ht
  filter_upwards [self_mem_nhdsWithin,hs.eventually_lt_const zero_lt_one,ht.eventually_lt_const hd]
    with r hr hs ht
  have hr' : 0 < r := hr
  have hw (z : ℂ) (hz : ‖z‖ ≤ 5*r) := hi (show dist z 0 < d by rw [dist_zero_right]; exact hz.trans_lt ht)
  refine ⟨min (k*r^2/4) (r/80),hr',by positivity,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hu,he,hf⟩ := tangent_disk hr' hk'
      (by linarith only [hs,mul_pos hk' hr']) hz
    exact ⟨(hw z hu).1 he,hf⟩
  · intro z hz he
    exact ((hw z hz).2 he).trans_le (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hk.le) (sq_nonneg _))
  · intro z hz he
    have hx := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm z).trans hz) 2
    rw [sq_abs] at hx
    have h₁ : z.re^2/(20*r) ≤ 5*r/4 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hx])
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hk'.le
    apply (hw z hz).1
    linarith only [he,h₁,h₂,mul_lt_mul_of_pos_right hs hr',hr']
  intro z he hz hx _ hy
  have h₁ := pow_le_pow_left₀ hr'.le (show r ≤ |z.re| by linarith only [hx,hr']) 2
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans
    (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2)) hk.le
  rw [sq_abs] at h₁
  have h₃ : r/20 ≤ z.re^2/(20*r) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [h₁])
  exact ⟨by linarith only [h₂,(hw z hz).2 he,min_le_left (k*r^2/4) (r/80)],
    by linarith only [h₃,hy,min_le_right (k*r^2/4) (r/80)]⟩

end UniqueCFT.Geometry.Kelvin
end
