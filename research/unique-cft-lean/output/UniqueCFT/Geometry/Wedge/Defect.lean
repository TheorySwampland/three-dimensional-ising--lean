module

public import UniqueCFT.Geometry.Wedge.Corner
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# From summable conditional information to pointwise corner control

The inner limit is over successively better matrix approximations. The
outer index can be chosen so that the information costs are summable.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge.Corner

open MeasureTheory Filter
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem ae_liminf_vanish {F : ℕ → ℕ → α → ℝ≥0∞}
    (hm : ∀ j m, Measurable (F j m))
    (hs : (∑' j, liminf (fun m => ∫⁻ t, F j m t ∂μ) atTop) ≠ ∞) :
    ∀ᵐ t ∂μ, Tendsto (fun j => liminf (fun m => F j m t) atTop) atTop (𝓝 0) := by
  let G (j : ℕ) (t : α) := liminf (fun m => F j m t) atTop
  have hg (j : ℕ) : Measurable (G j) := Measurable.liminf (hm j)
  have ht : ∫⁻ t, ∑' j, G j t ∂μ ≠ ∞ := by
    rw [lintegral_tsum (fun j => (hg j).aemeasurable)]
    exact ne_top_of_le_ne_top hs (tsum_le_tsum (fun j => lintegral_liminf_le (hm j)))
  filter_upwards [ae_lt_top (Measurable.tsum hg) ht] with t h
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne

/-- A positive weight may diverge at an exceptional time. In the
modular application this is the hyperbolic sine kernel. -/
theorem ae_vanishing {η : ℕ → ℕ → α → ℝ} {w : α → ℝ≥0∞}
    (hw : ∀ᵐ t ∂μ, 0 < w t)
    (hm : ∀ j m, Measurable (fun t => w t * (ENNReal.ofReal (η j m t))^2))
    (hs : (∑' j, liminf (fun m => ∫⁻ t, w t * (ENNReal.ofReal (η j m t))^2 ∂μ)
      atTop) ≠ ∞) :
    ∀ᵐ t ∂μ, Vanishing (fun j m => η j m t) := by
  filter_upwards [hw, ae_liminf_vanish hm hs] with t ht hlim
  intro δ hδ
  have hp : 0 < w t * (ENNReal.ofReal δ)^2 :=
    bot_lt_iff_ne_bot.mpr (mul_ne_zero ht.ne' (pow_ne_zero _
      (ENNReal.ofReal_pos.mpr hδ).ne'))
  filter_upwards [hlim.eventually (gt_mem_nhds hp)] with j hj
  by_contra! h
  refine hj.not_ge (le_liminf_of_le ?_ ?_)
  · isBoundedDefault
  filter_upwards [h] with m hm
  exact mul_le_mul_right (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal hm) _) _

end UniqueCFT.Geometry.Wedge.Corner
end
