module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.Basic.Complex.Basic

/-! The coordinate ideal of a finite formal power series ring over
a field is its maximal ideal. Adic completeness therefore applies to
division in a distinguished extra variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries IsLocalRing

variable {σ k : Type} [Field k]

theorem maximal_iff (f : MvPowerSeries σ k) :
    f ∈ maximalIdeal (MvPowerSeries σ k) ↔ constantCoeff f = 0 := by
  rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not]

private theorem variables_aux (s : Finset σ) (f : MvPowerSeries σ k)
    (hf : ∀ d : σ →₀ ℕ, (∀ i ∈ s, d i = 0) → coeff d f = 0) :
    f ∈ Ideal.span (Set.range X) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [eq_zero_iff_forall_coeff_zero.mpr (fun d => hf d (by simp))]
    exact zero_mem _
  | @insert i s _ ih =>
    let m := Finsupp.single i 1
    let q : MvPowerSeries σ k := fun d => coeff (d + m) f
    have hq : f - X i ^ 1 * q ∈ Ideal.span (Set.range X) := by
      apply ih
      intro d hd
      rw [map_sub,X_pow_eq,coeff_monomial_mul]
      by_cases hm : m ≤ d
      · rw [ite_eq_left hm,one_mul,sub_eq_zero]
        change coeff d f = coeff (d-m+m) f
        rw [tsub_add_cancel_of_le hm]
      have hi : d i = 0 := Nat.eq_zero_of_not_pos fun h => hm (Finsupp.single_le_iff.mpr h)
      rw [ite_eq_right hm,sub_zero]
      apply hf d
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi
      exact hd j hj
    have hx : X i ^ 1 * q ∈ Ideal.span (Set.range X) := by
      rw [pow_one]
      exact Ideal.mul_mem_right q _ (Ideal.subset_span (Set.mem_range_self i))
    simpa only [sub_add_cancel] using add_mem hq hx

theorem maximal_variables (σ k : Type) [Field k] [Finite σ] :
    maximalIdeal (MvPowerSeries σ k) = Ideal.span (Set.range X) := by
  classical
  let _ := Fintype.ofFinite σ
  refine le_antisymm (fun f hf => ?_) (Ideal.span_le.mpr ?_)
  · apply variables_aux Finset.univ f
    intro d hd
    have he : d = 0 := Finsupp.ext fun i => hd i (Finset.mem_univ _)
    rw [he,coeff_zero_eq_constantCoeff_apply]
    exact (maximal_iff f).mp hf
  rintro _ ⟨i,rfl⟩
  exact (maximal_iff _).mpr (constantCoeff_X _)

theorem formal_complete (σ k : Type) [Field k] [Finite σ] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ k)) (MvPowerSeries σ k) := by
  rw [maximal_variables]
  infer_instance

end UniqueCFT.Rigidity.Approx
end
