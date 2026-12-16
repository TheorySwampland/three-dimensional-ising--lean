module

public import UniqueCFT.Entropy.Loop.Corner.GraphLip
public import UniqueCFT.Entropy.Loop.Corner.GraphMotion
public import UniqueCFT.Entropy.Inner.Polygon.Root
public import UniqueCFT.Entropy.Loop.TorqueInside
import Mathlib.Tactic.Linarith

/-! Transfer of the equality between the one-sided and symmetric
pressure readings from the bisector coordinate to vertical depth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Real Set MeasureTheory TwoSided Inner.Polygon

variable {S : Finset Site → ℝ} {s β y : ℝ}

theorem inverseDepth_depth (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (hy : 0 < y) :
    inverseDepth s β (depth s β y) = y := by
  have he := congrArg Complex.re (align_point hs hb hy)
  simp only [align_re,point,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,mul_one,add_zero,sub_zero,zero_add] at he
  unfold inverseDepth
  have hh := congrArg (fun t : ℝ => cos (β/2) * t) he
  unfold depth at hh ⊢
  linarith only [hh,congrArg (fun t : ℝ => (y-s)*t) (sin_sq_add_cos_sq (β/2))]

theorem depth_ae (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    QuasiMeasurePreserving (depth s β) (volume.restrict (Ioi 0)) volume := by
  refine ⟨(measurable_depth _ _).aemeasurable,Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA h
  rw [Measure.map_apply (measurable_depth _ _) hA,Measure.restrict_apply' measurableSet_Ioi]
  refine measure_mono_null ?_ (inverseDepth_null hs hb h)
  rintro y ⟨hy,hy'⟩
  exact ⟨depth s β y,hy,inverseDepth_depth hs hb hy'⟩

theorem align_inside (S : Finset Site → ℝ) (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (z : ℂ) :
    inside S (graph s β) (align s β z) = rootCost S (left s β) z := by
  have he (w : ℂ) : align s β w = rotation (turn β) w + -(rotation (turn β) (diskCenter s)) := by
    rw [align,map_sub,sub_eq_add_neg]
  rw [he]
  exact inside_motion S _ _ (fun w => by rw [←he,align_mem hs hb]) z

theorem align_pressure (S : Finset Site → ℝ) (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (z : ℂ) :
    pressure S (graph s β) (align s β z) = pressure S (left s β) z := by
  have he (w : ℂ) : align s β w = rotation (turn β) w + -(rotation (turn β) (diskCenter s)) := by
    rw [align,map_sub,sub_eq_add_neg]
  rw [he]
  exact pressure_motion S _ _ (fun w => by rw [←he,align_mem hs hb]) z

theorem left_eq_of_graph_eq (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2))
    (h : ∀ᵐ x : ℝ, inside S (graph s β) (Complex.mk (-profile s β x) (-x)) =
      pressure S (graph s β) (Complex.mk (-profile s β x) (-x))) :
    ∀ᵐ y ∂volume.restrict (Ioi 0), rootCost S (left s β) (-point s β y) =
      pressure S (left s β) (-point s β y) := by
  filter_upwards [(depth_ae hs hb).ae h,ae_restrict_mem measurableSet_Ioi] with y he hy
  rw [← align_inside S hs hb,← align_pressure S hs hb,align_point hs hb hy]
  exact he

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
