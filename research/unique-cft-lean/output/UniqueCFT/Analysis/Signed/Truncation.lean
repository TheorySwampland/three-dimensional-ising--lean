module

public import UniqueCFT.Analysis.Signed.Clip
public import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extension of a separated determinant estimate to L¹

Use the two-point bound on the absolute values of clipped readings.
Fatou's lemma first gives integrability of the full signed products.
Dominated convergence then passes every entry of the determinant to
the limit on the original joint space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open Filter MeasureTheory
open scoped Topology ENNReal

variable {Ω : Type*} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
    {F G H J : Ω → ℝ} {C D : ℝ}

variable (m n P) in
/-- The same pairing estimates restricted to square integrable readings. -/
structure SquareEstimate (C D : ℝ) : Prop where
  pair : ∀ {F H : Ω → ℝ}, Reading P m F → Reading P n H → MemLp F 2 P → MemLp H 2 P →
    Pair P C F H
  det : ∀ {F G H J : Ω → ℝ}, Reading P m F → Reading P m G → Reading P n H → Reading P n J →
    MemLp F 2 P → MemLp G 2 P → MemLp H 2 P → MemLp J 2 P → Minor P D F G H J

theorem product_norm (h : Pair P C (fun x => |F x|) (fun x => |H x|)) :
    (∫ x, ‖F x * H x‖ ∂P) ≤ (1 + C) * size P F * size P H := by
  simp only [Pair, cov, size, abs_abs] at h
  rw [size, size]
  simp only [Real.norm_eq_abs, abs_mul]
  linarith only [(abs_le.mp h).2]

variable [IsFiniteMeasure P]

theorem SquareEstimate.integrable_product (h : SquareEstimate m n P C D) (hC : 0 ≤ C)
    (hf : Reading P m F) (hh : Reading P n H) : Integrable (fun x => F x * H x) P := by
  let f (k : ℕ) (x : Ω) := clip k (F x) * clip k (H x)
  have hi (k : ℕ) : Integrable (f k) P := (hf.clip_two k).integrable_mul (hh.clip_two k)
  have ht (x : Ω) : Tendsto (fun k => f k x) atTop (𝓝 (F x * H x)) :=
    (tendsto_clip _).mul (tendsto_clip _)
  have hb k : (∫⁻ x, ‖f k x‖ₑ ∂P) ≤ ENNReal.ofReal ((1 + C) * size P F * size P H) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi k)]
    apply ENNReal.ofReal_le_ofReal
    have hp := h.pair (hf.clipped k).abs (hh.clipped k).abs (hf.clip_two k).abs (hh.clip_two k).abs
    refine (product_norm (F := clip k ∘ F) (H := clip k ∘ H) hp).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.clip_le k) (by positivity)) (hh.clip_le k)
      (size_nonneg _ _) (mul_nonneg (by positivity) (size_nonneg _ _))
  have hs : (∫⁻ x, ‖F x * H x‖ₑ ∂P) =
      ∫⁻ x, liminf (fun k => ‖f k x‖ₑ) atTop ∂P :=
    lintegral_congr fun x => (ht x).eNorm.liminf_eq.symm
  refine ⟨hf.integrable.aestronglyMeasurable.mul hh.integrable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, hs]
  exact ((lintegral_liminf_le' (u := atTop) (fun k => (hi k).aemeasurable.eNorm)).trans
    (liminf_le_of_frequently_le' (.of_forall hb))).trans_lt ENNReal.ofReal_lt_top

theorem SquareEstimate.extend (h : SquareEstimate m n P C D) (hC : 0 ≤ C) :
    Estimate P m n C D := by
  constructor
  · intro F H hf hh
    have hi := h.integrable_product hC hf hh
    refine ⟨hi, ?_⟩
    exact le_of_tendsto_of_tendsto' (hf.tendsto_cov hh hi).abs
      ((hf.tendsto_size.const_mul C).mul hh.tendsto_size)
      fun k => h.pair (hf.clipped k) (hh.clipped k) (hf.clip_two k) (hh.clip_two k)
  · intro F G H J hf hg hh hj
    have h₁ := hf.tendsto_cov hh (h.integrable_product hC hf hh)
    have h₂ := hg.tendsto_cov hj (h.integrable_product hC hg hj)
    have h₃ := hf.tendsto_cov hj (h.integrable_product hC hf hj)
    have h₄ := hg.tendsto_cov hh (h.integrable_product hC hg hh)
    have hu := ((hf.tendsto_size.const_mul D).mul hg.tendsto_size).mul hh.tendsto_size
    exact le_of_tendsto_of_tendsto' ((h₁.mul h₂).sub (h₃.mul h₄)).abs
      (hu.mul hj.tendsto_size) fun k =>
        h.det (hf.clipped k) (hg.clipped k) (hh.clipped k) (hj.clipped k)
          (hf.clip_two k) (hg.clip_two k) (hh.clip_two k) (hj.clip_two k)

end UniqueCFT.Signed

end
