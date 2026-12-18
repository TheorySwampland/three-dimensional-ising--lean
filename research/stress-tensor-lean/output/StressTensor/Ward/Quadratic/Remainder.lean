module

public import StressTensor.Ward.Quadratic.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The spatial derivative of the cubic Taylor error is quadratic in
the distance from the center. This gives a mesh-independent Lipschitz
estimate after the division by the lattice spacing. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Quadratic

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

open Metric
open scoped ContDiff

private theorem derivative_lipschitz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Point 2 → F} (hg : Differentiable ℝ g) {C : ℝ}
    (h : ∀ z, ‖iteratedFDeriv ℝ 1 g z‖ ≤ C) (x y : Point 2) :
    ‖g y - g x‖ ≤ C * ‖y-x‖ := by
  apply (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hg z) _
    (Set.mem_univ _) (Set.mem_univ _)
  exact fun z _ => by simpa only [norm_iteratedFDeriv_one] using h z

private theorem gradient_error (f : RealTest) (x u : Point 2) :
    ‖fderiv ℝ f (x+u) - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x u‖ ≤
      SchwartzMap.seminorm ℝ 0 3 f * ‖u‖ ^ 2 := by
  let g := fderiv ℝ f
  have hg : ContDiff ℝ 2 g := f.smooth'.fderiv_right (by simp)
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hb (z : Point 2) : ‖iteratedFDeriv ℝ 1 (fderiv ℝ g) z‖ ≤ SchwartzMap.seminorm ℝ 0 3 f := by
    unfold g
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 3 z
  have hc := convex_closedBall x ‖u‖
  have hx := mem_closedBall_self (x := x) (norm_nonneg u)
  have hu : x+u ∈ closedBall x ‖u‖ := by simp [mem_closedBall, dist_eq_norm]
  have hd (z : Point 2) (hz : z ∈ closedBall x ‖u‖) :
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ SchwartzMap.seminorm ℝ 0 3 f * ‖u‖ := by
    refine (derivative_lipschitz hg'.differentiable_one hb x z).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall, dist_eq_norm] using hz)
      (apply_nonneg _ _)
  have he := hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hg.differentiable (by norm_num) z) hd hx hu
  simpa only [g, add_sub_cancel_left, mul_assoc, sq] using he

private def cubic (f : RealTest) (x u : Point 2) :=
  f (x+u) - (f x + fderiv ℝ f x u + coefficient f x u 2 / 2)

private theorem cubic_deriv (f : RealTest) (x u : Point 2) :
    HasFDerivAt (cubic f x)
      (fderiv ℝ f (x+u) - (fderiv ℝ f x + fderiv ℝ (fderiv ℝ f) x u)) u := by
  let J := fderiv ℝ (fderiv ℝ f) x
  have hsym : IsSymmSndFDerivAt ℝ f x := f.smooth'.contDiffAt.isSymmSndFDerivAt (by simp)
  have hquad : HasFDerivAt (fun z => coefficient f x z 2 / 2) (J u) u := by
    have h := (J.hasFDerivAt.clm_apply (hasFDerivAt_id u)).mul_const (2 : ℝ)⁻¹
    have he : (2 : ℝ)⁻¹ • ((J u).comp (ContinuousLinearMap.id ℝ _) + J.flip u) = J u := by
      ext z
      simp only [smul_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul]
      have hs : J z u = J u z := hsym z u
      rw [hs]
      ring
    simp only [id_eq] at h
    rw [he] at h
    simpa only [coefficient, iteratedFDeriv_two_apply, J, div_eq_mul_inv] using h
  have hf : HasFDerivAt (fun z => f (x + z)) (fderiv ℝ f (x+u)) u := by
    exact (f.hasFDerivAt (x+u)).comp u ((hasFDerivAt_id u).const_add x)
  exact hf.sub (((fderiv ℝ f x).hasFDerivAt.const_add (f x)).add hquad)

private theorem cubic_diff (f : RealTest) (x u v : Point 2) :
    |cubic f x u - cubic f x v| ≤ SchwartzMap.seminorm ℝ 0 3 f *
      max ‖u‖ ‖v‖ ^ 2 * ‖u - v‖ := by
  let r := max ‖u‖ ‖v‖
  have hu : u ∈ closedBall 0 r := by simp [mem_closedBall, r]
  have hv : v ∈ closedBall 0 r := by simp [mem_closedBall, r]
  rw [← Real.norm_eq_abs]
  refine (convex_closedBall (0 : Point 2) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (cubic_deriv f x z).hasFDerivWithinAt) ?_ hv hu
  intro z hz
  rw [← sub_sub]
  refine (gradient_error f x z).trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _))
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [mem_closedBall, dist_zero_right] using hz) _

theorem remainder_slope {a : ℝ} (ha : 0 < a) (w : ℝ) (v : Fin 3 → RealTest) (o : Site) :
    SlopeBound 2 (size v w 2) a o (remainder a w v o) := by
  intro i j d
  have h := cubic_diff (v d) (latticePoint a o) (offset a o i) (offset a o j)
  have he (x : Site) : latticePoint a o + offset a o x = latticePoint a x := add_sub_cancel _ _
  rw [offset_dist ha] at h
  simp only [cubic, he] at h
  simp only [remainder, ← sub_div, abs_div, abs_of_pos ha]
  rw [div_le_iff₀ ha]
  refine h.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (size_component v w 2 d) (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

end StressTensor.Ward.Quadratic
end
