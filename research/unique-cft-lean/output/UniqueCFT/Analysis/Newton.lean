module

public import UniqueCFT.Analysis.Harmonic
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The Newtonian kernel in Euclidean three-space is harmonic away from the
pole. We keep the coordinate norm and the Euclidean radius distinct. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology ContDiff

variable {x y : Point 2}

theorem radius_sub_pos (h : x ≠ y) : 0 < radius (x - y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩)

theorem radius_sub_sq (x y : Point 2) :
    radius (x - y) ^ 2 = ∑ j : Fin 3, (x j - y j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem contDiffAt_radius_sub (h : x ≠ y) :
    ContDiffAt ℝ ∞ (fun p => radius (p - y)) x := by
  have hp := Real.sqrt_pos.mp (radius_sub_pos h)
  exact (show ContDiffAt ℝ ∞ (fun p : Point 2 => ∑ j, ((p - y) j) ^ 2) x by
    fun_prop).sqrt hp.ne'

/-- All derivatives of the Coulomb kernel exist locally off its pole. -/
theorem contDiffAt_newton (A : ℝ) (h : x ≠ y) :
    ContDiffAt ℝ ∞ (fun p => A / radius (p - y)) x :=
  contDiffAt_const.fun_div (contDiffAt_radius_sub h) (radius_sub_pos h).ne'

theorem partial_sq_dist (x y : Point 2) (i : Fin 3) :
    fderiv ℝ (fun p : Point 2 => ∑ j : Fin 3, (p j - y j) ^ 2) x (Pi.single i 1)
      = 2 * (x i - y i) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
    ((hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (y j)).pow 2)
  rw [h.fderiv]
  simp [Pi.single_apply, mul_ite, two_mul]

theorem partial_radius_sub (h : x ≠ y) (i : Fin 3) :
    fderiv ℝ (fun p => radius (p - y)) x (Pi.single i 1)
      = (x i - y i) / radius (x - y) := by
  have hp := Real.sqrt_pos.mp (radius_sub_pos h)
  have hd : DifferentiableAt ℝ (fun p : Point 2 => ∑ j : Fin 3, (p j - y j) ^ 2) x := by
    fun_prop
  unfold radius
  simp only [Pi.sub_apply]
  rw [fderiv_sqrt hd hp.ne', smul_apply, partial_sq_dist, smul_eq_mul]
  ring

theorem partial_newton (A : ℝ) (h : x ≠ y) (i : Fin 3) :
    fderiv ℝ (fun p => A / radius (p - y)) x (Pi.single i 1)
      = -A * (x i - y i) * (radius (x - y) ^ 3)⁻¹ := by
  have hp := (radius_sub_pos h).ne'
  have hr := (contDiffAt_radius_sub h).differentiableAt (by simp)
  have hd := ((hasDerivAt_inv hp).comp_hasFDerivAt x hr.hasFDerivAt).const_mul A
  change fderiv ℝ (fun p : Point 2 => A * ((fun z : ℝ => z⁻¹) ∘ (fun q => radius (q-y))) p) x
    (Pi.single i 1) = _
  rw [hd.fderiv, smul_apply, smul_apply, partial_radius_sub h]
  simp only [smul_eq_mul]
  field_simp

theorem second_partial_newton (A : ℝ) (h : x ≠ y) (i : Fin 3) :
    fderiv ℝ (fun p => fderiv ℝ (fun q => A / radius (q - y)) p (Pi.single i 1))
      x (Pi.single i 1) =
      A / radius (x - y) ^ 5 * (3 * (x i - y i) ^ 2 - radius (x - y) ^ 2) := by
  have he : (fun p => fderiv ℝ (fun q => A / radius (q - y)) p (Pi.single i 1)) =ᶠ[𝓝 x]
      (fun p => -A * (p i - y i) * (radius (p - y) ^ 3)⁻¹) :=
    (eventually_ne_nhds h).mono fun _ hp => partial_newton A hp i
  have hp := (radius_sub_pos h).ne'
  have hr := (contDiffAt_radius_sub h).differentiableAt (by simp)
  have hf := ((hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const (y i)).const_mul (-A)
  have hg := (hasDerivAt_inv (pow_ne_zero 3 hp)).comp_hasFDerivAt x (hr.hasFDerivAt.pow 3)
  have hd := hf.fun_mul hg
  rw [he.fderiv_eq]
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, partial_radius_sub h, nsmul_eq_mul]
  norm_num
  field_simp
  ring

/-- The sum of the three pure second derivatives of a Coulomb kernel vanishes. -/
theorem laplacian3_newton (A : ℝ) (h : x ≠ y) :
    laplacian3 (fun p => A / radius (p - y)) x = 0 := by
  simp only [laplacian3, second_partial_newton A h, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← radius_sub_sq]
  norm_num

end UniqueCFT
end
