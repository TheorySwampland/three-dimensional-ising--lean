module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real finite differences of arbitrary order. We invert the
matrix only on the unscaled integer nodes, so all coefficients are
independent of the step and of the target normed space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Stencil

open Matrix

def node (n : ℕ) (i : Fin (n + 2)) : ℝ := (i.val : ℝ)

def weight (n : ℕ) : Fin (n + 2) → ℝ :=
  (fun i : Fin (n + 2) => if i.val = 1 then (1 : ℝ) else 0) ᵥ* (vandermonde (node n))⁻¹

def cost (n : ℕ) : ℝ := ∑ i, |weight n i|

theorem node_bounds (n : ℕ) (i : Fin (n + 2)) : 0 ≤ node n i ∧ node n i ≤ n + 1 := by
  unfold node
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast (Nat.le_of_lt_succ i.isLt)⟩

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem moment (n : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    ∑ i, weight n i * node n i ^ k = if k = 1 then 1 else 0 := by
  let V := vandermonde (node n)
  have hu : IsUnit V.det := by
    apply isUnit_iff_ne_zero.mpr
    apply det_vandermonde_ne_zero_iff.mpr
    intro i j h
    exact Fin.ext (Nat.cast_injective (R := ℝ) h)
  let v := fun i : Fin (n + 2) => if i.val = 1 then (1 : ℝ) else 0
  have he : weight n ᵥ* V = v := by
    change v ᵥ* V⁻¹ ᵥ* V = _
    rw [vecMul_vecMul, nonsing_inv_mul V hu, vecMul_one]
  exact congrFun he ⟨k, Nat.lt_succ_of_le hk⟩

theorem sum_weight (n : ℕ) : ∑ i, weight n i = 0 := by
  simpa using moment n (k := 0) (Nat.zero_le _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slope (n : ℕ) (t : ℝ) (f : ℝ → E) : E :=
  t⁻¹ • ∑ i, weight n i • f (node n i * t)

theorem slope_sub (n : ℕ) (t : ℝ) (f g : ℝ → E) :
    slope n t (fun s => f s - g s) = slope n t f - slope n t g := by
  simp only [slope, smul_sub, Finset.sum_sub_distrib]

theorem slope_const (n : ℕ) (t : ℝ) (x : E) : slope n t (fun _ => x) = 0 := by
  rw [slope, ← Finset.sum_smul, sum_weight, zero_smul, smul_zero]

theorem norm_slope {n : ℕ} {t M : ℝ} {f : ℝ → E} (ht : 0 < t)
    (hf : ∀ i, ‖f (node n i * t)‖ ≤ M) :
    ‖slope n t f‖ ≤ t⁻¹ * (cost n * M) := by
  rw [slope, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), cost, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

end UniqueCFT.Stencil
end
