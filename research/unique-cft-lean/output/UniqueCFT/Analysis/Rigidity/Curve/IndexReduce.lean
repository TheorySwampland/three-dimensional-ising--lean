module

public import UniqueCFT.Analysis.Rigidity.Curve.IndexAdd
public import UniqueCFT.Analysis.Rigidity.Curve.CoefficientSigns
public import UniqueCFT.Analysis.Rigidity.Curve.Pseudo

/-! The first argument of the index is the denominator.
Eliminating one term in the numerator costs only the sign of
the leading coefficient of the specialized denominator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial SignType
open scoped Classical

theorem index_pseudo (m n : ℕ) (p q : ℝ[X]) :
    index p (pseudo m n p q) = (sign (p.coeff m) : ℝ) * index p q := by
  rw [pseudo_eq,index_add,index_C]

private theorem cast_sign_ne {x : ℝ} (h : x ≠ 0) : (sign x : ℝ) ≠ 0 := by
  rcases h.lt_or_gt with hh|hh
  · rw [sign_neg hh,coe_neg_one]; exact neg_ne_zero.mpr one_ne_zero
  rw [sign_pos hh,coe_one]; exact one_ne_zero

theorem index_reduce {p q p' q' : ℝ[X]} {m n N : ℕ}
    (hp : Matches p p') (hq : Matches q q')
    (hm : p.natDegree = m) (hn : q.natDegree = n) (hle : m ≤ n) (hN : m+n ≤ N)
    (h : p.natDegree + (pseudo m n p q).natDegree < N →
      index p (pseudo m n p q) = index p' (pseudo m n p' q')) :
    index p q = index p' q' := by
  by_cases he : p = 0
  · rw [he,hp.is_zero.mp he,zero_index,zero_index]
  have hf : p.coeff m ≠ 0 := by rw [←hm,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr he
  apply mul_left_cancel₀ (cast_sign_ne hf)
  rw [←index_pseudo m n,hp m,←index_pseudo m n]
  rcases pseudo_drop hle hm hn with h₀|ht
  · rcases Nat.eq_zero_or_pos n with hn'|hn'
    · have hg := pseudo_drop hle (hp.degree_eq.symm.trans hm) (hq.degree_eq.symm.trans hn)
      have hz := hg.resolve_right (by rw [hn']; exact Nat.not_lt_zero _)
      rw [h₀,hz,index_zero,index_zero]
    apply h
    rw [h₀,natDegree_zero]
    omega
  exact h (by omega)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IndexBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) : Prop :=
  ∀ p q : E → ℝ[X], AnalyticPoly p → AnalyticPoly q →
    Tests (fun y z => (p y).natDegree + (q y).natDegree < N →
      index (p y) (q y) = index (p z) (q z))

theorem IndexBound.ordered {N : ℕ} (h : IndexBound E N)
    {p q : E → ℝ[X]} (hp : AnalyticPoly p) (hq : AnalyticPoly q) :
    Tests (fun y z => (p y).natDegree ≤ (q y).natDegree →
      (p y).natDegree + (q y).natDegree ≤ N → index (p y) (q y) = index (p z) (q z)) := by
  let R := fun m n (y : E) => pseudo m n (p y) (q y)
  let P := fun m n y z =>
    (p y).natDegree + (R m n y).natDegree < N →
      index (p y) (R m n y) = index (p z) (R m n z)
  let s := Finset.range (N+1)
  have ht (m n) : Tests (P m n) := h _ _ hp (hp.reduce hq m n)
  have hs := Tests.finite s (fun m y z => ∀ n ∈ s, P m n y z)
    (fun m _ => Tests.finite s (P m) (fun n _ => ht m n))
  refine ((hp.tests.pair hq.tests).pair hs).mono ?_
  rintro y z ⟨⟨h₁,h₂⟩,h₃⟩ hle hN
  exact index_reduce h₁ h₂ rfl rfl hle hN
    (h₃ _ (Finset.mem_range.mpr (by omega)) _ (Finset.mem_range.mpr (by omega)))

end UniqueCFT.Rigidity.Curve
end
