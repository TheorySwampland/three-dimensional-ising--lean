module

public import UniqueCFT.Entropy.Strip.Lower.Diagonal

/-! Light-cone comparison for the strip rate. The geometric and algebraic
inputs below concern finite rectangles only. A fixed boost fits them
between paired zero-time rectangles with a square-root margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

open Real

variable {J : ℝ → ℝ → ℝ → ℝ} {C a b u v z : ℝ}

private theorem perturbed_length (v : ℝ) :
    Tendsto (fun L : ℝ => (L + v * √L) / L) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => v / √L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  rw [← add_zero (1 : ℝ)]
  refine (h.const_add 1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hs := sqrt_pos.mpr hL
  field_simp
  rw [add_mul, mul_add, mul_left_comm (√L) v (√L), ← sq, sq_sqrt hL.le]

/-- The logarithmic separation calculation requires both signs of the
longitudinal perturbation, so v is an arbitrary real constant. -/
theorem RectangleLaw.perturbed_limit (h : RectangleLaw J C) (hz : 0 < z)
    (hu : 0 < u) (v : ℝ) :
    Tendsto (fun L : ℝ => J (u * √L) (L + v * √L) z / L) atTop (𝓝 (rectangleRate J z)) := by
  have he := perturbed_length v
  have ht : Tendsto (fun L : ℝ => L + v * √L) atTop atTop := by
    refine (tendsto_id.atTop_mul_pos zero_lt_one he).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact mul_div_cancel₀ _ hL.ne'
  refine h.diagonal_rescale hz (tendsto_sqrt_atTop.const_mul_atTop hu) ht ?_ he
  have hh : Tendsto (fun L : ℝ => u / √L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have hm := (hh.div he one_ne_zero).div_atTop ht
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (eventually_gt_atTop 0)]
    with L hL hp
  simp only [Pi.div_apply]
  have hs := sqrt_pos.mpr hL
  field_simp
  rw [sq_sqrt hL.le]

/-- At fixed null edges a,b the two boosted windows are sandwiched by
zero-time strips. The constants may depend on the edges. -/
def WedgeComparison (J I : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    ∃ u v U V : ℝ, 0 < u ∧ 0 < U ∧ ∀ᶠ L : ℝ in atTop,
      J (u * √L) (L + v * √L) (√(a*b)) ≤ I L a b ∧
      I L a b ≤ J (U * √L) (L + V * √L) (√(a*b))

/-- Finite-window information has increasing differences under the two
nested changes of wedge edges. -/
def WedgeDifference (I : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ a A b B : ℝ, 0 < a → a < A → 0 < b → b < B →
    ∀ᶠ L : ℝ in atTop, 0 ≤ I L a b - I L A b - I L a B + I L A B

variable {I : ℝ → ℝ → ℝ → ℝ}

theorem WedgeComparison.limit (h : WedgeComparison J I) (hj : RectangleLaw J C)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun L : ℝ => I L a b / L) atTop (𝓝 (rectangleRate J (√(a*b)))) := by
  obtain ⟨u, v, U, V, hu, hU, he⟩ := h a b ha hb
  have hz := sqrt_pos.mpr (mul_pos ha hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hj.perturbed_limit hz hu v)
    (hj.perturbed_limit hz hU V) ?_ ?_
  · filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with L hh hL
    exact div_le_div_of_nonneg_right hh.1 hL.le
  · filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with L hh hL
    exact div_le_div_of_nonneg_right hh.2 hL.le

theorem RectangleLaw.log_four_corner (h : RectangleLaw J C)
    (hw : WedgeComparison J I) (hd : WedgeDifference I) :
    LogFourCorner (rectangleRate J) :=
  logFourCorner_of_limits I (fun _ _ => hw.limit h) hd

theorem RectangleLaw.log_convex (h : RectangleLaw J C) (hC : 0 ≤ C)
    (hw : WedgeComparison J I) (hd : WedgeDifference I) :
    ConvexOn ℝ univ (rectangleRate J ∘ Real.exp) :=
  (h.log_four_corner hw hd).convex hC (fun _ => h.rate_le)

theorem RectangleLaw.continuousAt (h : RectangleLaw J C) (hC : 0 ≤ C)
    (hw : WedgeComparison J I) (hd : WedgeDifference I) (hz : 0 < z) :
    ContinuousAt (rectangleRate J) z :=
  (h.log_four_corner hw hd).continuousAt hC (fun _ => h.rate_le) hz

end UniqueCFT.Entropy.Sweep
end
