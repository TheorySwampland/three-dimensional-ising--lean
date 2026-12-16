module

public import UniqueCFT.Conformal.Radial.Strong
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Translated round windows and the real sphere subspaces. The
radius is Euclidean even though the norm on the test-function domain
is the coordinate sup norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Coupling QFTInfra.Foundation Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def insideAt (c : Point 2) (r : ℝ) := {x | radius (x-c) < r}

def outsideAt (c : Point 2) (r : ℝ) := {x | r < radius (x-c)}

def sphereAt (μ : FieldLaw) (c : Point 2) (r : ℝ) : Submodule ℝ (Ambient μ) :=
  localSpace μ (insideAt c r) ⊓ localSpace μ (outsideAt c r)

theorem closed_sphereAt (μ : FieldLaw) (c : Point 2) (r : ℝ) :
    IsClosed (sphereAt μ c r : Set (Ambient μ)) :=
  (closed_localSpace μ _).inter (closed_localSpace μ _)

instance sphereAt_complete (μ : FieldLaw) (c : Point 2) (r : ℝ) :
    CompleteSpace (sphereAt μ c r) :=
  (closed_sphereAt μ c r).completeSpace_coe

@[simp] theorem insideAt_zero (r : ℝ) : insideAt 0 r = inside r := by simp [insideAt,inside]

@[simp] theorem outsideAt_zero (r : ℝ) : outsideAt 0 r = outside r := by simp [outsideAt,outside]

@[simp] theorem sphereAt_unit (μ : FieldLaw) : sphereAt μ 0 1 = sphere μ := by
  rw [sphereAt,insideAt_zero,outsideAt_zero,sphere]

theorem radius_is_norm (x : Point 2) : radius x = ‖WithLp.toLp 2 x‖ := by
  simp [radius,EuclideanSpace.norm_eq]

theorem radius_sub (x y : Point 2) : radius (x-y) = radius (y-x) := by
  rw [radius_is_norm,radius_is_norm,WithLp.toLp_sub,WithLp.toLp_sub,norm_sub_rev]

theorem radius_triangle (x y z : Point 2) :
    radius (x-z) ≤ radius (x-y) + radius (y-z) := by
  simp only [radius_is_norm,WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem radius_add (x y : Point 2) : radius (x+y) ≤ radius x + radius y := by
  simp only [radius_is_norm,WithLp.toLp_add]
  exact norm_add_le _ _

variable {c d : Point 2} {r s : ℝ}

theorem insideAt_subset (h : r + radius (c-d) ≤ s) : insideAt c r ⊆ insideAt d s :=
  fun x hx => (radius_triangle x c d).trans_lt ((add_lt_add_left hx _).trans_le h)

theorem outsideAt_subset (h : r + radius (c-d) ≤ s) : outsideAt d s ⊆ outsideAt c r := by
  intro x hx
  have ht := (h.trans_lt hx).trans_le (radius_triangle x c d)
  exact lt_of_add_lt_add_right ht

theorem insideAt_contained (c : Point 2) (r : ℝ) : insideAt c r ⊆ inside (r + radius c) := by
  simpa using insideAt_subset (c := c) (d := 0) (r := r) le_rfl

theorem insideAt_center (c : Point 2) (hr : 0 < r) : c ∈ insideAt c r := by
  simpa [insideAt,radius_is_norm] using hr

theorem sphereAt_inside (μ : FieldLaw) (c : Point 2) (r : ℝ) :
    sphereAt μ c r ≤ localSpace μ (insideAt c r) := inf_le_left

theorem sphereAt_outside (μ : FieldLaw) (c : Point 2) (r : ℝ) :
    sphereAt μ c r ≤ localSpace μ (outsideAt c r) := inf_le_right

end UniqueCFT.Radial
end
