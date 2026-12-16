module

public import UniqueCFT.Entropy.Transfer.Density
import Mathlib.Tactic.Ring

/-!
# Observing both endpoints under the joint law

An estimate under the product of the two marginals controls the error
when the endpoint labels come from the same sample. The comparison is
performed at each index before taking any limit.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open MeasureTheory Mixing Filter
open scoped Topology

variable {Ω Ξ A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Fintype A] [Fintype B] {μ : Measure Ω} {ν : Measure Ξ} {T : A → B → ℝ}

structure JointDraw (μ : Measure Ω) (T : A → B → ℝ) where
  left : Ω → A
  right : Ω → B
  measurable : ∀ F : A → B → ℝ, Measurable (fun ω => F (left ω) (right ω))
  integral : ∀ F : A → B → ℝ, (∫ ω, F (left ω) (right ω) ∂μ) =
    ∑ a, ∑ b, T a b * F a b

namespace JointDraw

variable [IsFiniteMeasure μ] (D : JointDraw μ T)

theorem mem (F : A → B → ℝ) : MemLp (fun ω => F (D.left ω) (D.right ω)) 2 μ := by
  obtain ⟨C, hC⟩ := exists_abs_bound F
  exact MemLp.of_bound (D.measurable F).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _ _)

def lift (F : A → B → ℝ) : Lp ℝ 2 μ := (D.mem F).toLp _

theorem lift_ae (F : A → B → ℝ) :
    D.lift F =ᵐ[μ] (fun ω => F (D.left ω) (D.right ω)) :=
  (D.mem F).coeFn_toLp

theorem dist_sq (F G : A → B → ℝ) :
    dist (D.lift F) (D.lift G) ^ 2 = ∑ a, ∑ b, T a b * (F a b - G a b) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def,
    ← D.integral (fun a b => (F a b - G a b) ^ 2)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (D.lift F) (D.lift G), D.lift_ae F, D.lift_ae G]
    with ω h hF hG
  simp only [h, Pi.sub_apply, hF, hG, Real.inner_apply, sq]

theorem dist_le [IsFiniteMeasure ν] (R : Draw ν T) {C : ℝ} (hC : 0 ≤ C)
    (h1 : (∑ a, ∑ b, T a b) = 1) (ho : CrossRatioBound T C) (F G : A → B → ℝ) :
    dist (D.lift F) (D.lift G) ≤ Real.sqrt C * dist (R.lift F) (R.lift G) := by
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg), mul_pow,
    Real.sq_sqrt hC, D.dist_sq, R.dist_sq, Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ?_
  have hu := ho.entry_upper a b
  rw [h1, mul_one] at hu
  rw [← mul_assoc (col T b), ← mul_assoc, mul_comm (col T b)]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

/-- Treat the joint label as one finite alphabet with a trivial second
factor. This lets us reuse the finite-observation continuity theorem. -/
def packed (h1 : (∑ a, ∑ b, T a b) = 1) :
    Draw μ (fun (p : A × B) (_ : Unit) => T p.1 p.2) where
  left ω := (D.left ω, D.right ω)
  right _ := ()
  measurable F := D.measurable (fun a b => F (a,b) ())
  integral F := by
    rw [D.integral (fun a b => F (a,b) ())]
    simp [col, row, Fintype.sum_prod_type, h1]

end JointDraw
end UniqueCFT.Entropy.Transfer
end
