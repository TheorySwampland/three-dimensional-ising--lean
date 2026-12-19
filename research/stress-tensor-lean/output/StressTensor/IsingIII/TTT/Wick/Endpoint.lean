module

public import StressTensor.IsingIII.TTT.Wick.Propagator
public import StressTensor.IsingIII.TTT.Wick.Derivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! A derivative at the arrival point contributes one minus sign.
Commuting displacement derivatives makes the Clifford index outermost. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

variable {x y : Point 2}

private theorem jet_swap (hx : x ≠ 0) (i j : Index) (w : Word) :
    jet (i :: j :: w) x = jet (j :: i :: w) x := by
  have hs := jet_smooth hx w
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change diff i (diff j (jet w)) x = diff j (diff i (jet w)) x
  unfold diff
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hs.isSymmSndFDerivAt (by simp) _ _

/-- Move the derivative defining a Clifford component past all
endpoint derivatives, while staying off the coincidence set. -/
theorem jet_append_single (hx : x ≠ 0) (w : Word) (i : Index) :
    jet (w ++ [i]) x = jet (i :: w) x := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    have he : jet (w ++ [i]) =ᶠ[𝓝 x] jet (i :: w) :=
      (eventually_ne_nhds hx).mono fun _ hn => ih hn
    change diff j (jet (w ++ [i])) x = _
    rw [diff, he.fderiv_eq]
    exact jet_swap hx j i w

private theorem arrival (hxy : x ≠ y) (r w : Word) (c : ℝ) :
    wordDiff r (fun z => c * jet w (x - z)) y =
      ((-1 : ℝ) ^ r.length * c) * jet (r ++ w) (x - y) := by
  induction r generalizing y with
  | nil => simp [wordDiff]
  | cons i r ih =>
    have he : wordDiff r (fun z => c * jet w (x - z)) =ᶠ[𝓝 y]
        (fun z => ((-1 : ℝ) ^ r.length * c) * jet (r ++ w) (x - z)) :=
      (eventually_ne_nhds hxy.symm).mono fun _ hn => ih hn.symm
    have hd := (jet_smooth (sub_ne_zero.mpr hxy) (r ++ w)).differentiableAt (by simp)
    have ht := (hd.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)).const_mul
      ((-1 : ℝ) ^ r.length * c)
    rw [wordDiff, diff, he.fderiv_eq]
    simp only [Function.comp_def] at ht
    rw [ht.fderiv, List.length_cons, pow_succ, List.cons_append, jet, diff]
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, map_neg]
    ring

/-- Each arrival derivative acts through minus the identity. The left
endpoint derivatives all have positive orientation. -/
theorem endpoint_scaled (hxy : x ≠ y) (l r w : Word) (c : ℝ) :
    endpoint l r (fun u v => c * jet w (u - v)) x y =
      ((-1 : ℝ) ^ r.length * c) * jet (l ++ r ++ w) (x - y) := by
  induction l generalizing x with
  | nil => exact arrival hxy r w c
  | cons i l ih =>
    have he : (fun z => endpoint l r (fun u v => c * jet w (u - v)) z y) =ᶠ[𝓝 x]
        (fun z => ((-1 : ℝ) ^ r.length * c) * jet (l ++ r ++ w) (z - y)) :=
      (eventually_ne_nhds hxy).mono fun _ hn => ih hn
    have hd := (jet_smooth (sub_ne_zero.mpr hxy) (l ++ r ++ w)).differentiableAt (by simp)
    have ht := (hd.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).const_mul
      ((-1 : ℝ) ^ r.length * c)
    change diff i (fun z => endpoint l r (fun u v => c * jet w (u - v)) z y) x = _
    rw [diff, he.fderiv_eq]
    simp only [Function.comp_def, id_eq] at ht
    rw [ht.fderiv, List.cons_append, List.cons_append, jet, diff]
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]

theorem endpoint_jet (hxy : x ≠ y) (l r w : Word) :
    endpoint l r (propagator w) x y =
      (-1 : ℝ) ^ r.length * jet (l ++ r ++ w) (x - y) / (4 * Real.pi) := by
  have he : propagator w = fun u v => (4 * Real.pi)⁻¹ * jet w (u - v) := by
    funext u v
    rw [propagator, div_eq_mul_inv, mul_comm]
  rw [he, endpoint_scaled hxy, div_eq_mul_inv]
  ring

theorem endpoint_scalar (hxy : x ≠ y) (l r : Word) :
    endpoint l r (propagator []) x y =
      (-1 : ℝ) ^ r.length * jet (l ++ r) (x - y) / (4 * Real.pi) := by
  rw [endpoint_jet hxy, List.append_nil]

theorem endpoint_gamma (hxy : x ≠ y) (l r : Word) (i : Index) :
    endpoint l r (fun u v => -propagator [i] u v) x y =
      -((-1 : ℝ) ^ r.length * jet (i :: (l ++ r)) (x - y) / (4 * Real.pi)) := by
  have he : (fun u v => -propagator [i] u v) =
      fun u v => -(4 * Real.pi)⁻¹ * jet [i] (u - v) := by
    funext u v
    rw [propagator, div_eq_mul_inv, neg_mul, mul_comm]
  rw [he, endpoint_scaled hxy, jet_append_single (sub_ne_zero.mpr hxy), div_eq_mul_inv]
  ring

end StressTensor.IsingIII.TTT.Wick
end
