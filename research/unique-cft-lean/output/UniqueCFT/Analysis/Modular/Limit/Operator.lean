module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-!
# Strong convergence on a bounded operator family

Products allow a moving input vector. Exponentials use the ordinary
norm-convergent series with a common scalar majorant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def StrongOp (A : ι → E →L[ℂ] E) (l : Filter ι) (B : E →L[ℂ] E) : Prop :=
  ∀ x, Tendsto (fun i => A i x) l (𝓝 (B x))

namespace StrongOp

variable {A C : ι → E →L[ℂ] E} {B D : E →L[ℂ] E} {l : Filter ι} {K : ℝ}

theorem apply (h : StrongOp A l B) (ha : ∀ i, ‖A i‖ ≤ K)
    {x : ι → E} {y : E} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => A i (x i)) l (𝓝 (B y)) := by
  have hb := ((tendsto_iff_dist_tendsto_zero.mp hx).const_mul K).add
    (tendsto_iff_dist_tendsto_zero.mp (h y))
  rw [mul_zero, zero_add] at hb
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hb
  exact (dist_triangle _ (A i y) _).trans (add_le_add_left
    (((A i).dist_le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)) _)

theorem mul (h : StrongOp A l B) (ha : ∀ i, ‖A i‖ ≤ K) (hc : StrongOp C l D) :
    StrongOp (fun i => A i * C i) l (B * D) :=
  fun x => h.apply ha (hc x)

theorem pow (h : StrongOp A l B) (ha : ∀ i, ‖A i‖ ≤ K) (n : ℕ) :
    StrongOp (fun i => (A i)^n) l (B^n) := by
  induction n with
  | zero => simpa using (show StrongOp (fun _ : ι => (1 : E →L[ℂ] E)) l 1
      from fun _ => tendsto_const_nhds)
  | succ n ih =>
    simp only [pow_succ']
    exact h.mul ha ih

private theorem apply_pow_bound (h : ‖B‖ ≤ K) (n : ℕ) (x : E) :
    ‖(B^n) x‖ ≤ K^n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_assoc]
    exact (B.le_opNorm _).trans
      (mul_le_mul h ih (norm_nonneg _) ((norm_nonneg _).trans h))

variable [CompleteSpace E]

private theorem apply_exp (B : E →L[ℂ] E) (x : E) :
    NormedSpace.exp B x = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (B^n) x := by
  have hh := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).mapL
    ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ)
  exact hh.tsum_eq.symm

theorem exp (h : StrongOp A l B) (ha : ∀ i, ‖A i‖ ≤ K) :
    StrongOp (fun i => NormedSpace.exp (A i)) l (NormedSpace.exp B) := by
  intro x
  simp only [apply_exp]
  have hb := (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) K).mul_right ‖x‖
  refine tendsto_tsum_of_dominated_convergence hb
    (fun n => (h.pow ha n x).const_smul ((n.factorial : ℝ)⁻¹))
    (Eventually.of_forall fun i n => ?_)
  have hk : 0 ≤ K := (norm_nonneg _).trans (ha i)
  rw [norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg hk, mul_assoc]
  exact mul_le_mul_of_nonneg_left (apply_pow_bound (ha i) n x) (norm_nonneg _)

end StrongOp
end UniqueCFT.Modular
end
