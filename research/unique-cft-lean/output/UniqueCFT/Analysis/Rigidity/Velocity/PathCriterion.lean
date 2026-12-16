module

public import UniqueCFT.Analysis.Rigidity.Velocity.PathDual

/-! Express all path selection tests in terms of the ordered cost
of a balanced vector charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Path

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {K : ℕ → Set E} {L : ℝ}

theorem criterion (p : ℕ → E) (hk : ∀ i ≤ n, IsCompact (K i))
    (hc : ∀ i ≤ n, Convex ℝ (K i)) (hL : 0 ≤ L)
    (h : ∀ J : ℕ → E, (∑ i ∈ range (n+1), J i) = 0 →
      ∃ V : ℕ → E, (∀ i ≤ n, V i ∈ K i) ∧
        (∑ i ∈ range (n+1), ⟪J i,V i⟫) ≤ L * fare p J n) :
    ∃ V : ℕ → E, (∀ i ≤ n, V i ∈ K i) ∧
      ∀ i < n, ‖V (i+1)-V i‖ ≤ L*‖p (i+1)-p i‖ := by
  refine separate hk hc (R := fun i => L*‖p (i+1)-p i‖)
    (fun i _ => mul_nonneg hL (norm_nonneg _)) (fun q => ?_)
  let t := fun k => if h : k < n then q ⟨k,h⟩ else 0
  let Q : ℕ → E := fun k => Nat.casesOn k 0 t
  let J := fun i => Q (i+1)-Q i
  have he (k) : (∑ i ∈ range (k+1), J i) = t k := by
    rw [show (∑ i ∈ range (k+1), J i) = _ from sum_range_sub Q (k+1),
      show Q 0 = 0 from rfl,sub_zero]
  have hz : (∑ i ∈ range (n+1), J i) = 0 :=
    (he n).trans (dite_eq_right (lt_irrefl n))
  obtain ⟨V,hV,ht⟩ := h J hz
  refine ⟨V,hV,?_⟩
  rw [current_work hz V,fare,mul_sum,← sum_neg_distrib,
    ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at ht
  have hq (i : Fin n) : t i.val = q i := dite_eq_left i.isLt
  simpa only [he,hq,← inner_neg_right,neg_sub,mul_assoc] using ht

end UniqueCFT.Rigidity.Velocity.Path
end
