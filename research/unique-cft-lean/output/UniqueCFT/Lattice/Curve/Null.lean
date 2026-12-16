module

public import UniqueCFT.Lattice.Narrow.Family
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.NormNum

/-! Every seam covered by a curve of bounded variation has zero area.
Accumulated variation parametrizes the image even in the presence of
jumps or stationary pieces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.CurveCover

open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

theorem dimension {Γ : Set ℂ} (h : CurveCover Γ) : dimH Γ ≤ 1 := by
  classical
  obtain ⟨γ,u,v,_,hγ,hΓ⟩ := h
  let I := Icc u v
  let p := variationOnFromTo γ I u
  let S := p '' I
  let a := fun t => if ht : t ∈ S then ht.choose else u
  have ha (t : ℝ) (ht : t ∈ S) : a t ∈ I ∧ p (a t) = t := by
    rw [show a t = ht.choose from dite_eq_left ht]
    exact ht.choose_spec
  have hd (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) : dist (γ x) (γ y) ≤ dist (p x) (p y) := by
    rcases le_total x y with he|he
    · rw [dist_comm (p x),Real.dist_eq]
      exact (chord_le hγ hx hy he).trans (le_abs_self _)
    rw [dist_comm (γ x),Real.dist_eq]
    exact (chord_le hγ hy hx he).trans (le_abs_self _)
  have hf : LipschitzOnWith 1 (γ ∘ a) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Function.comp_apply,(ha x hx).2,(ha y hy).2,NNReal.coe_one,one_mul] using
      hd _ _ (ha x hx).1 (ha y hy).1
  have hi : Γ ⊆ (γ ∘ a) '' S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hΓ hz
    have hs : p x ∈ S := mem_image_of_mem _ hx
    refine ⟨_,hs,dist_le_zero.mp ?_⟩
    exact (hd _ _ (ha _ hs).1 hx).trans_eq (by rw [(ha _ hs).2,dist_self])
  exact (dimH_mono hi).trans (hf.dimH_image_le.trans
    ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ))

theorem volume_zero {Γ : Set ℂ} (h : CurveCover Γ) : volume Γ = 0 := by
  have hμ : (volume : Measure ℂ) ≪ hausdorffMeasure ((Module.finrank ℝ ℂ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_natCast]
    exact absolutelyContinuous_isAddHaarMeasure _ _
  apply measure_zero_of_dimH_lt (d := (Module.finrank ℝ ℂ : ℝ≥0))
    hμ
  exact h.dimension.trans_lt (by norm_num [Complex.finrank_real_complex])

end UniqueCFT.Narrow.CurveCover
end
