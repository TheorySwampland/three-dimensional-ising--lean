module

public import UniqueCFT.Analysis.Quadrature.Pack
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity

/-! The integral of the shifted sum over the unit cube is the
Lebesgue integral with the grid-density factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {H : ℕ} {A : ℝ}

theorem pack_integral (hH : 0 < H) (hf : Continuous f) (hs : ∀ x, A < ‖x‖ → f x = 0) :
    (∫ y in cell, pack H f ((H:ℝ)⁻¹ • y)) = (H:ℝ)^3 • ∫ x, f x := by
  have hi : Integrable f := by
    apply hf.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:Point) A) ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (hs x h)
  let g := fun y : Point => f ((H:ℝ)⁻¹ • y)
  have hg : Integrable g := (integrable_comp_smul_iff volume f
    (by positivity : (H:ℝ)⁻¹ ≠ 0)).mpr hi
  have hgi (z : Index) : Integrable (fun y => g (castIndex z+y)) :=
    ((measurePreserving_add_left volume (castIndex z)).integrable_comp_emb
      (measurableEmbedding_addLeft _)).mpr hg
  have he (z : Index) (y : Point) : g (castIndex z+y) =
      f (offset H z+(H:ℝ)⁻¹ • y) := by rw [offset]; exact congrArg f (smul_add _ _ _)
  have hz (z : Index) (hz : z ∉ active H A) : (∫ y in cell, g (castIndex z+y)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurable_cell] with y hy
    exact (he z y).trans (outside_active hH hs
      ((scaled_cell hH hy).trans (by norm_num)) hz)
  have hv : (∫ x, g x) = (H:ℝ)^3 • ∫ x, f x := by
    simpa [Point] using Measure.integral_comp_inv_smul_of_nonneg volume f
      (Nat.cast_nonneg (α := ℝ) H)
  rw [← hv,integral_cell hg,tsum_eq_sum hz,← integral_finsetSum (active H A)
    (f := fun z y => g (castIndex z+y)) (fun z _ => (hgi z).integrableOn)]
  apply setIntegral_congr_fun measurable_cell
  intro y hy
  dsimp only
  rw [pack_sum hH hs ((scaled_cell hH hy).trans (by norm_num))]
  exact Finset.sum_congr rfl fun z _ => (he z y).symm

omit [NormedSpace ℝ E] in
theorem pack_integrableOn (hH : 0 < H) (hf : Continuous f) (hs : ∀ x, A < ‖x‖ → f x = 0) :
    IntegrableOn (fun y => pack H f ((H:ℝ)⁻¹ • y)) cell := by
  have hh : Continuous (fun y : Point => ∑ z ∈ active H A,
      f (offset H z + (H:ℝ)⁻¹ • y)) := by
    exact continuous_finsetSum _ fun _ _ => hf.comp (by fun_prop)
  refine ((hh.continuousOn.integrableOn_compact (isCompact_closedBall (0:Point) 1)).mono_set
      (show cell ⊆ Metric.closedBall (0:Point) 1 from fun x hx =>
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact norm_cell hx))).congr ?_
  filter_upwards [ae_restrict_mem measurable_cell] with y hy
  exact (pack_sum hH hs ((scaled_cell hH hy).trans (by norm_num))).symm

end UniqueCFT.Rigidity.Quadrature
end
