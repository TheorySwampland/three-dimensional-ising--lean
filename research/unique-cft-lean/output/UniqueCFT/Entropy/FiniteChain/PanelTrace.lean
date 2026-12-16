module

public import UniqueCFT.Entropy.FiniteChain.PanelEntry

/-! A trace identity for multiplication by a diagonal block and the
three-row identity for matrix averaging. Only the indicated entries of
the ambient operator contribute. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel

open Amplification
open scoped Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : Panel H) {N : VonNeumannAlgebra H} {i : Fin 3} {X : H →L[ℂ] H}
    {Z : r.Total →L[ℂ] r.Total}

private theorem expect_left (hz : Z ∈ r.algebra N) (he : entry Z i i = diag r.Label X)
    (B : H →L[ℂ] H) :
    expect r.vacuum (r.block i i B * Z) = (r.row i).form (B * X) := by
  have hv := r.inner_entry hz he (star B)
  rw [← expect_star_mul, r.block_star, star_star] at hv
  exact hv

private theorem row_star (i : Fin 3) (X : H →L[ℂ] H) :
    star ((r.row i).form X) = (r.row i).form (star X) := by
  simp only [Sample.form, LinearMap.sum_apply, star_sum, expect_star]

theorem block_central (N : VonNeumannAlgebra H) (i : Fin 3) {B : H →L[ℂ] H}
    (hb : ∀ X ∈ N, (r.row i).form (B*X) = (r.row i).form (X*B))
    (Z : r.Total →L[ℂ] r.Total) (hz : Z ∈ r.algebra N) :
    expect r.vacuum (r.block i i B * Z) = expect r.vacuum (Z * r.block i i B) := by
  obtain ⟨X, hx, he⟩ := mem_lift.mp (entry_mem hz i i)
  have ht : entry (star Z) i i = diag r.Label (star X) := by rw [entry_star, ← he, diag_star]
  rw [r.expect_left hz he.symm, hb X hx]
  apply star_injective
  rw [r.row_star, ← expect_star, star_mul, star_mul, r.block_star, r.expect_left (star_mem hz) ht]

theorem block_average (N : VonNeumannAlgebra H) {B : VonNeumannAlgebra H} {n : ℕ}
    (f : Chart B n) (h : (r.row 1).form = f.average (r.row 0).form)
    (Z : r.Total →L[ℂ] r.Total) (hz : Z ∈ r.algebra N) :
    inner ℂ (r.block 2 1 1 r.vacuum) (Z r.vacuum) =
      (n : ℂ)⁻¹ * ∑ i, ∑ j, inner ℂ (r.block 2 0 (f.unit j i) r.vacuum)
        (Z (r.block 1 0 (f.unit j i) r.vacuum)) := by
  obtain ⟨X, _, he⟩ := mem_lift.mp (entry_mem hz 2 1)
  rw [r.inner_entry hz he.symm, star_one, one_mul, h, f.average_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [r.block_apply, r.block_apply, inner_put_left, ← entry_apply, ← he, r.vacuum_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← diag_star, f.unit_star, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← diag_mul, ← diag_mul, r.inner_embed, mul_assoc]

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel
end
