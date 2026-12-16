module

public import UniqueCFT.Geometry.Polygon.Symmetry
public import UniqueCFT.Entropy.Inner.Polygon.Root
public import UniqueCFT.Entropy.Repair.Motion
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! A rigid motion or a reflection reindexes the orientation average at
each root. Reflection in the arc bisector fixes the rounded polygon. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set TwoSided Geometry Geometry.Polygon
open scoped ComplexConjugate

variable {S : Finset Site → ℝ} {A B : Set ℂ}

theorem rootCost_motion (S : Finset Site → ℝ) (b : Circle) (d : ℂ)
    (h : ∀ w, rotation b w + d ∈ B ↔ w ∈ A) (z : ℂ) :
    rootCost S B (rotation b z + d) = rootCost S A z := by
  rw [rootCost, rootCost, ← integral_mul_left_eq_self _ b]
  apply integral_congr_ae
  filter_upwards with a
  apply congrArg (lower S)
  ext i
  have he : rotation (b * a) (embed i) = rotation b (rotation a (embed i)) := by
    simp only [rotation_apply, Circle.coe_mul, mul_assoc]
  change rotation b z + d + rotation (b * a) (embed i) ∈ B ↔ z + rotation a (embed i) ∈ A
  rw [he, add_right_comm, ← map_add, h]

theorem rootCost_reflect (hs : FlipInvariant S) (b : Circle)
    (h : ∀ w, (b : ℂ) * conj w ∈ B ↔ w ∈ A) (z : ℂ) :
    rootCost S B ((b : ℂ) * conj z) = rootCost S A z := by
  rw [rootCost, rootCost, ← integral_mul_left_eq_self _ b, ← integral_inv_eq_self _ orientation]
  apply integral_congr_ae
  filter_upwards with a
  apply lower_flip hs
  intro i
  simp only [condition, mem_ofPred, rotation_apply, embed_horizontalFlip, Circle.coe_mul,
    Circle.coe_inv_eq_conj, mul_assoc]
  simpa only [rotation_apply, map_add, map_mul, mul_add, mul_assoc]
    using h (z + rotation a (embed i))

theorem arcReflection_capPoint (n : ℕ) (r θ : ℝ) :
    arcReflection n (capPoint r 0 θ) = capPoint r 0 (turn n - θ) := by
  simpa only [asComplex, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, normal, capPoint, zero_add]
    using arcReflection_normal n r θ

theorem rootCost_arc_reflect (hs : FlipInvariant S) (n : ℕ) (l r θ : ℝ) :
    rootCost S (rounded n l r) (capPoint r 0 (turn n - θ)) =
      rootCost S (rounded n l r) (capPoint r 0 θ) := by
  rw [← arcReflection_capPoint]
  exact rootCost_reflect hs (arcUnit n) (mem_arcReflection n l r) _

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
