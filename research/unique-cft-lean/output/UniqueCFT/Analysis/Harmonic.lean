module

public import QFTInfra.Foundation.TestFunction

/-! Directional derivatives along the coordinate axes of three-space.
The trace is Euclidean although the coordinate space uses the supremum norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation Filter
open scoped Topology

/-- The ordinary Laplacian in the three real spacetime coordinates. -/
def laplacian3 (u : Point 2 → ℝ) (x : Point 2) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1)

variable {u v : Point 2 → ℝ} {x : Point 2}

/-- The first directional derivative of a twice continuously differentiable
function is differentiable. -/
theorem differentiableAt_direction (hu : ContDiffAt ℝ 2 u x) (e : Point 2) :
    DifferentiableAt ℝ (fun y => fderiv ℝ u y e) x :=
  ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

/-- The Laplacian depends only on a germ. -/
theorem laplacian3_congr (h : u =ᶠ[𝓝 x] v) : laplacian3 u x = laplacian3 v x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (fun y => fderiv ℝ u y (Pi.single i 1)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ v y (Pi.single i 1)) :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ hy => congrArg (fun f : Point 2 →L[ℝ] ℝ =>
      f (Pi.single i 1)) hy
  rw [he.fderiv_eq]

/-- Linearity under addition at a point of twice continuous differentiability. -/
theorem laplacian3_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    laplacian3 (fun y => u y + v y) x = laplacian3 u x + laplacian3 v x := by
  unfold laplacian3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e : Point 2 := Pi.single i 1
  have he : (fun y => fderiv ℝ (fun p => u p + v p) y e) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ u y e + fderiv ℝ v y e) := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hy hz
    rw [fderiv_fun_add (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))]
    rfl
  rw [he.fderiv_eq, fderiv_fun_add (differentiableAt_direction hu e) (differentiableAt_direction hv e)]
  rfl

/-- Scalar multiplication commutes with the Laplacian. -/
theorem laplacian3_const_mul (c : ℝ) (hu : ContDiffAt ℝ 2 u x) :
    laplacian3 (fun y => c * u y) x = c * laplacian3 u x := by
  unfold laplacian3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e : Point 2 := Pi.single i 1
  have he : (fun y => fderiv ℝ (fun p => c * u p) y e) =ᶠ[𝓝 x]
      (fun y => c * fderiv ℝ u y e) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    rw [fderiv_const_mul (hy.differentiableAt (by norm_num))]
    rfl
  rw [he.fderiv_eq, fderiv_const_mul (differentiableAt_direction hu e)]
  rfl

theorem laplacian3_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    laplacian3 (fun y => u y - v y) x = laplacian3 u x - laplacian3 v x := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (laplacian3_add hu ((contDiffAt_const (c := (-1 : ℝ))).mul hv)).trans
      (congrArg (laplacian3 u x + ·) (laplacian3_const_mul (-1) hv))

end UniqueCFT
end
