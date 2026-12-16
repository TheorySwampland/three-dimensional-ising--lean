module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-!
# Complete systems of matrix units

The index set is arbitrary. Strong summation of the diagonal is enough
to bound and sum every repeated matrix coefficient of a bounded operator.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Matrix units with full support, allowing infinite multiplicity. -/
structure Units (H ι : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  e : ι → ι → H →L[ℂ] H
  mul : ∀ i j k, e i j * e j k = e i k
  zero : ∀ i j k l, j ≠ k → e i j * e k l = 0
  adj : ∀ i j, star (e i j) = e j i
  total : ∀ x : H, HasSum (fun i => e i i x) x

namespace Units

variable (u : Units H ι)

theorem inner_unit (i j k l : ι) (x y : H) :
    inner ℂ (u.e i j x) (u.e k l y) = inner ℂ x ((u.e j i * u.e k l) y) := by
  calc
    _ = inner ℂ x ((star (u.e i j)) (u.e k l y)) :=
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = _ := by rw [u.adj]; rfl

theorem unit_sq (i j : ι) (x : H) :
    ‖u.e i j x‖ ^ 2 = (inner ℂ x (u.e j j x)).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),u.inner_unit,u.mul]
  rfl

theorem diag_norm (i j : ι) (x : H) :
    ‖u.e i j x‖ = ‖u.e j j x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),u.unit_sq,u.unit_sq]

theorem norm_le (i j : ι) (x : H) : ‖u.e i j x‖ ≤ ‖x‖ := by
  rw [u.diag_norm]
  by_cases he : ‖u.e j j x‖ = 0
  · rw [he]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he))
  rw [← sq,u.unit_sq]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem sum_sq (s : Finset ι) (j : ι → ι) (x : ι → H) :
    ‖∑ i ∈ s, u.e i (j i) (x i)‖ ^ 2 = ∑ i ∈ s, ‖u.e i (j i) (x i)‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),sum_inner]
  change (∑ k ∈ s, inner ℂ (u.e k (j k) (x k)) (∑ i ∈ s, u.e i (j i) (x i))).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
  · exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  intro k _ hki
  rw [u.inner_unit,u.zero _ _ _ _ hki.symm]
  simp

theorem sum_le (s : Finset ι) (a : H →L[ℂ] H) (i j : ι) (x : H) :
    ‖∑ k ∈ s, u.e k i (a (u.e j k x))‖ ≤ ‖a‖ * ‖∑ k ∈ s, u.e k k x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow,u.sum_sq s (fun _ => i) (fun k => a (u.e j k x)),u.sum_sq s (fun k => k) (fun _ => x),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h := a.le_opNorm (u.e j k x)
  rw [u.diag_norm] at h
  exact (u.norm_le _ _ _).trans h

theorem summable (a : H →L[ℂ] H) (i j : ι) (x : H) :
    Summable fun k => u.e k i (a (u.e j k x)) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
  have hp := add_pos_of_nonneg_of_pos (norm_nonneg a) one_pos
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (u.total x).summable
    (ε/(‖a‖+1)) (div_pos hε hp)
  refine ⟨s, fun t ht => (u.sum_le t a i j x).trans_lt ?_⟩
  have h := (lt_div_iff₀ hp).mp (hs t ht)
  linarith only [h, norm_nonneg (∑ k ∈ t, u.e k k x)]

end Units
end UniqueCFT.Entropy.TypeI
end
