module

public import UniqueCFT.Geometry.Sector.Bounds
public import UniqueCFT.Geometry.Sector.TiltForm
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two upper comparisons for the finite-speed aperture. The central
disk is bounded by the trace of its positive matrix. At a bounded
angle the prescribed continuous profile admits a uniform quadratic
majorant with arbitrarily small error at the reference angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge RayCut Set Filter
open scoped Topology

variable {F : Profile} {p : Point} {M ε C b : ℝ}

theorem trace_mem (hf : Fits 1 1 0 F) (hd : 0 < depth 0 p) (hh : 0 < height 0 p)
    (ht : depth 0 p + p.2.2 < b) :
    p ∈ sector (b⁻¹ • F) b := by
  have hv : height 0 p ≤ p.2.2 := sub_le_self _ (div_nonneg (sq_nonneg _) hd.le)
  have hb : 0 < b := (add_pos hd (hh.trans_le hv)).trans ht
  refine ⟨?_,hv.trans_lt ((lt_add_of_pos_left _ hd).trans ht)⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hc : Continuous (fun q : Point => depth 0 q + q.2.2) :=
    depth_continuous.add (continuous_snd.comp continuous_snd)
  filter_upwards [depth_continuous.continuousAt.eventually (lt_mem_nhds hd),
    (height_continuous hd).eventually (lt_mem_nhds hh),
    hc.continuousAt.eventually (gt_mem_nhds ht)] with q hs hw hq
  refine ⟨hs,hw,fun y => ?_⟩
  have hm : light 1 (-y) q ≤ b*(1+y^2) := by
    have hl : 0 ≤ quadratic q 1 y := by
      have h := price_pos hs hw y
      rw [price_eq hs hw] at h
      exact ((div_pos_iff_of_pos_right (determinant_pos hs hw)).mp h).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq.le (by positivity : 0 ≤ 1+y^2))
    unfold light
    unfold quadratic at hl
    linarith only [hl]
  have he := (light_bound hs hw 1 (-y) y).trans
    (mul_le_mul_of_nonneg_right hm (price_pos hs hw y).le)
  have hu : F y ≤ 1+y^2 := by simpa [parabola] using hf.upper y
  rw [Pi.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hb]
  refine hu.trans (le_of_mul_le_mul_left ?_ (by positivity : 0 < 1+y^2))
  linarith only [he]

theorem quadratic_cover (hf : Fits 1 1 0 F) (M : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, |z| < M → ∀ y : ℝ,
      F y ≤ F z + ε + C * (y-z)^2 := by
  let K := Icc (-(M+1)) (M+1)
  have hc : UniformContinuousOn F K :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuous.continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hc ε he
  let d := min 1 δ
  have hd : 0 < d := lt_min one_pos hδ
  let A := (1+2*M^2)/d^2
  have ha : 0 < A := by unfold A; positivity
  refine ⟨2+A, by positivity, fun z hz y => ?_⟩
  rcases lt_or_ge |y-z| d with h|h
  · have hz' : z ∈ K := abs_le.mp ((hz.trans (lt_add_one _)).le)
    have hy' : y ∈ K := abs_le.mp (by
      linarith only [abs_sub_abs_le_abs_sub y z,hz,h.trans_le (min_le_left _ _)])
    have hy := hu y hy' z hz' (by
      rw [Real.dist_eq]; exact h.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hy
    exact (sub_lt_iff_lt_add'.mp ((le_abs_self _).trans_lt hy)).le.trans
      (le_add_of_nonneg_right (by positivity))
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h 2) ha.le
  rw [sq_abs,show A * d^2 = 1+2*M^2 from div_mul_cancel₀ _ (by positivity)] at ht
  have hzz := pow_le_pow_left₀ (abs_nonneg _) hz.le 2
  rw [sq_abs] at hzz
  have hy : F y ≤ 1+y^2 := by simpa [parabola] using hf.upper y
  linarith only [hy,ht,hzz,hf.lower z,he,sq_nonneg (y-2*z)]

theorem thin_mem (hf : Fits 1 1 0 F)
    (hc : ∀ z : ℝ, |z| < M → ∀ y : ℝ, F y ≤ F z + ε + C*(y-z)^2)
    (hb : 0 < b) (hd : 0 < depth 0 p) (hh : 0 < height 0 p)
    (hu : height 0 p < b) (hv : C * height 0 p < b)
    (hz : |p.2.1 / depth 0 p| < M)
    (hs : depth 0 p * (F (p.2.1 / depth 0 p) + ε) < b) :
    p ∈ sector (b⁻¹ • F) b := by
  refine ⟨?_,hu⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hv' : ContinuousAt (fun q => C * height 0 q) p := (height_continuous hd).const_mul C
  have hs' : ContinuousAt (fun q : Point => depth 0 q * (F (q.2.1 / depth 0 q) + ε)) p :=
    depth_continuous.continuousAt.mul ((hf.continuous.continuousAt.comp
      (angle_continuous hd)).add_const ε)
  filter_upwards [depth_continuous.continuousAt.eventually (lt_mem_nhds hd),
    (height_continuous hd).eventually (lt_mem_nhds hh),
    hv'.eventually (gt_mem_nhds hv), (angle_continuous hd).abs.eventually (gt_mem_nhds hz),
    hs'.eventually (gt_mem_nhds hs)] with q hq hw h₁ h₂ h₃
  refine ⟨hq,hw,fun y => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hb,price,mul_add]
  refine (hc _ h₂ y).trans (add_le_add ?_ ?_)
  · rw [← div_eq_mul_inv,le_div_iff₀ hq,mul_comm]
    exact h₃.le
  · rw [← mul_div_assoc, le_div_iff₀ hw, mul_right_comm C]
    exact mul_le_mul_of_nonneg_right h₁.le (sq_nonneg _)

end UniqueCFT.Geometry.Sector.Wing
end
