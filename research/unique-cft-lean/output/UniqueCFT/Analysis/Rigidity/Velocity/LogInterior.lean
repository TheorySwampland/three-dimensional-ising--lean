module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogConstraint
import Mathlib.Tactic.Linarith

/-! A positive value of the cleared constraint excludes zeros of
each factor, keeps both variables off the boundary and bounds the
original logarithmic slope independently of the product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Metric Filter
open scoped Topology Classical

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : ι → E → ℝ) {r : ℝ}

theorem inside (hr : 0 < r) {z : E × (ι → ℝ)}
    (hz : z ∈ box r) (hp : 0 < constraint f r z) :
    z ∈ interior (box r) ∧ (∀ i, f i z.1 ≠ 0) ∧
      constraint f r z ≤ (∏ i, f i z.1)^2*r^2*2 ∧ ‖slope f z‖ ≤ 2*r := by
  let u := ∏ i, f i z.1
  have hh : quad (numerator f z) < u^2 * (r^2-quad z.1) * (2-weight z.2) := sub_pos.mp hp
  have h := (quad_nonneg _).trans_lt hh
  have hk := pos_of_mul_pos_left h (sub_nonneg.mpr (show weight z.2 ≤ 2 from hz.2))
  have hw := pos_of_mul_pos_right h hk.le
  have hx := pos_of_mul_pos_right hk (sq_nonneg _)
  have hu := pos_of_mul_pos_left hk hx.le
  have hn : u ≠ 0 := by rintro he; rw [he] at hu; norm_num at hu
  have hf : ∀ i, f i z.1 ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _)
  have he : u^2 * (r^2-quad z.1) * (2-weight z.2) ≤ u^2*r^2*2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (quad_nonneg _)) hu.le)
      (sub_le_self _ (weight_nonneg _)) hw.le (by positivity)
  refine ⟨?_,hf,(sub_le_self _ (quad_nonneg _)).trans he,?_⟩
  · have h₁ : ‖z.1‖ < r := by
      have ht := (norm_le_quad _).trans_lt (sub_pos.mp hx)
      nlinarith [norm_nonneg z.1]
    have h₂ : ContinuousAt (fun u : E × (ι → ℝ) => weight u.2) z :=
      (weight_analytic _).continuousAt.comp continuousAt_snd
    apply mem_interior_iff_mem_nhds.mpr
    have H₁ : ∀ᶠ u in 𝓝 z, ‖u.1‖ < r :=
      continuousAt_fst.norm.eventually (gt_mem_nhds h₁)
    have H₂ : ∀ᶠ u in 𝓝 z, weight u.2 < 2 :=
      h₂.eventually (gt_mem_nhds (sub_pos.mp hw))
    filter_upwards [H₁,H₂] with y hy hy'
    exact ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact hy.le),hy'.le⟩
  have hs := (norm_le_quad _).trans ((hh.le).trans he)
  rw [numerator_eq f z hf, norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hs
  have hq : ‖slope f z‖^2 ≤ r^2*2 := by
    apply le_of_mul_le_mul_left _ hu
    rw [← mul_assoc]
    exact hs
  nlinarith [norm_nonneg (slope f z),sq_nonneg r]

end UniqueCFT.Rigidity.Velocity.LogBound
end
