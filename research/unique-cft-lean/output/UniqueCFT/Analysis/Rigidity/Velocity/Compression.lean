module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Choose

/-! Preserve a finite-dimensional family of linear statistics with
nonnegative weights and a bound on the number of sample points.
The new sample is selected from the specified part of the original one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {ι : Type*} {s : Finset ι} {w : ι → ℝ}

theorem compress (z : ι → Y) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ m ≤ Module.finrank ℝ Y + 1, ∃ (j : Fin m → ι) (u : Fin m → ℝ),
      (∀ k, j k ∈ s) ∧ (∀ k, 0 < u k) ∧ (∑ k, u k) = (∑ i ∈ s, w i) ∧
      (∑ k, u k • z (j k)) = ∑ i ∈ s, w i • z i := by
  classical
  rcases (sum_nonneg hw).eq_or_lt with h | h
  · refine ⟨0,Nat.zero_le _,Fin.elim0,fun _ => 0,fun k => k.elim0,fun k => k.elim0,?_,?_⟩
    · simpa only [sum_const_zero] using h
    have hz := (sum_eq_zero_iff_of_nonneg hw).mp h.symm
    rw [Fintype.sum_empty]
    exact (sum_eq_zero fun i hi => by rw [hz i hi,zero_smul]).symm
  have ht := s.centerMass_mem_convexHull hw h (z := z) (s := z '' (s : Set ι))
    (fun i hi => ⟨i,hi,rfl⟩)
  obtain ⟨κ,hκ,p,b,hp,ha,hb,h₁,he⟩ := eq_pos_convex_span_of_mem_convexHull ht
  choose j hj hj' using fun k => hp (Set.mem_range_self k)
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ,
    ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1),
    j ∘ e,fun k => (∑ i ∈ s, w i) * b (e k),fun k => hj (e k),
    fun k => mul_pos h (hb _),?_,?_⟩
  · rw [← mul_sum,e.sum_comp b,h₁,mul_one]
  simp only [Function.comp_apply,hj',mul_smul,← Finset.smul_sum]
  rw [e.sum_comp (fun k => b k • p k),he,centerMass,smul_inv_smul₀ h.ne']

end UniqueCFT.Rigidity.Velocity
end
