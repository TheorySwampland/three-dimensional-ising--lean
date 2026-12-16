module

public import UniqueCFT.Entropy.FiniteChain.Panel
import Mathlib.Tactic.Linarith

/-! A row and column of the amplified algebra can be compressed to a
single entry in the original algebra. Both vector norms decrease under
this compression, including the norm of the adjoint on the vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel

open Amplification
open scoped Classical InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : Panel H) {N : VonNeumannAlgebra H}
    {X : r.Total →L[ℂ] r.Total} {a : H →L[ℂ] H} {i j : Fin 3}

theorem inner_entry (hX : X ∈ r.algebra N) (he : entry X i j = diag r.Label a)
    (b : H →L[ℂ] H) :
    ⟪r.block i j b r.vacuum, X r.vacuum⟫_ℂ = (r.row j).form (star b * a) := by
  have hv : X r.vacuum i = ∑ k, entry X i k (r.embed k) := by
    have h := blocks_apply (entry X) r.vacuum i
    rw [blocks_entry] at h
    exact h
  rw [block_apply, inner_put_left, vacuum_apply, hv, inner_sum, Finset.sum_eq_single j]
  · rw [he, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← diag_star, ← mul_apply_eq_comp, ← diag_mul, r.inner_embed]
  · intro k _ hk
    obtain ⟨c, _, hc⟩ := mem_lift.mp (entry_mem hX i k)
    rw [← hc, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← diag_star, ← mul_apply_eq_comp, ← diag_mul]
    exact r.inner_other hk.symm _
  · simp

theorem inner_block (i j : Fin 3) (a b : H →L[ℂ] H) :
    ⟪r.block i j b r.vacuum, r.block i j a r.vacuum⟫_ℂ =
      (r.row j).form (star b * a) := by
  rw [block_apply, block_apply, inner_put_left, put_apply, ite_eq_left rfl, vacuum_apply,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← diag_star, ← mul_apply_eq_comp, ← diag_mul, r.inner_embed]

theorem block_sq (i j : Fin 3) (a : H →L[ℂ] H) :
    ‖r.block i j a r.vacuum‖^2 = ((r.row j).form (star a * a)).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), r.inner_block]
  rfl

theorem entry_le (hX : X ∈ r.algebra N) (he : entry X i j = diag r.Label a) :
    ((r.row j).form (star a * a)).re ≤ ‖X r.vacuum‖^2 := by
  have hu := norm_inner_le_norm (𝕜 := ℂ) (r.block i j a r.vacuum) (X r.vacuum)
  rw [r.inner_entry hX he a] at hu
  have hv := (Complex.re_le_norm _).trans hu
  rw [← r.block_sq i j a] at hv ⊢
  nlinarith [sq_nonneg (‖r.block i j a r.vacuum‖ - ‖X r.vacuum‖)]

theorem entry_star_le (hX : X ∈ r.algebra N) (he : entry X i j = diag r.Label a) :
    ((r.row i).form (a * star a)).re ≤ ‖star X r.vacuum‖^2 := by
  have hh : entry (star X) j i = diag r.Label (star a) := by
    rw [entry_star, he, diag_star]
  simpa only [star_star] using r.entry_le (star_mem hX) hh

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel
end
