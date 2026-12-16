module

public import UniqueCFT.Analysis.Rigidity.Chain.Tariff
import Mathlib.Tactic.Linarith

/-! Removing any edge from a shortest path of positive profit loses
more work than the fee saved, after paying for the two new endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {β ε : ℝ} {n : ℕ} {p : ℕ → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem separate (g : E → E → ℝ) (p : ℕ → E) {i n : ℕ} (hi : i < n) :
    (∑ j ∈ range n, g (p j) (p (j+1))) =
      (∑ j ∈ range i, g (p j) (p (j+1))) + g (p i) (p (i+1)) +
        ∑ j ∈ range (n-(i+1)), g (p (i+1+j)) (p (i+1+(j+1))) := by
  have he : i+1+(n-(i+1)) = n := Nat.add_sub_of_le hi
  conv_lhs => rw [← he,sum_range_add,sum_range_succ]
  rfl

theorem profit_cut (h : 0 < profit β ε v ω p n) {i : ℕ} (hi : i < n)
    (hl : profit β ε v ω p i ≤ 0)
    (hr : profit β ε v ω (fun j => p (i+1+j)) (n-(i+1)) ≤ 0) :
    fee β ε v (p i) (p (i+1)) <
      |edge ω (p i) (p (i+1))| + cap β v (p i) + cap β v (p (i+1)) := by
  let q := fun j => p (i+1+j)
  have hw : work ω p n = work ω p i + edge ω (p i) (p (i+1)) + work ω q (n-(i+1)) :=
    separate (edge ω) p hi
  have he : expense (fee β ε v) p n = expense (fee β ε v) p i +
      fee β ε v (p i) (p (i+1)) + expense (fee β ε v) q (n-(i+1)) :=
    separate (fee β ε v) p hi
  have hu := (abs_add_le (work ω p i + edge ω (p i) (p (i+1)))
    (work ω q (n-(i+1)))).trans (add_le_add_left (abs_add_le _ _) _)
  change profit β ε v ω q (n-(i+1)) ≤ 0 at hr
  unfold profit at h hl hr
  rw [hw,he] at h
  rw [show q 0 = p (i+1) from rfl,show q (n-(i+1)) = p n by
    rw [show q (n-(i+1)) = p (i+1+(n-(i+1))) from rfl,Nat.add_sub_of_le hi]] at hr
  linarith only [h,hl,hr,hu]

theorem profit_pos_length (h : 0 < profit β ε v ω p n) (hv : 0 ≤ v (p 0)) : 0 < n := by
  by_contra! hh
  obtain rfl := Nat.eq_zero_of_le_zero hh
  simp only [profit,work,expense,range_zero,sum_empty,abs_zero] at h
  linarith only [h,show 0 ≤ cap β v (p 0) from Real.rpow_nonneg hv _]

theorem profit_shortest (hp : ∀ i ≤ n, p i ∈ S)
    (h : 0 < profit β ε v ω p n)
    (hm : ∀ m < n, ∀ u : ℕ → E, (∀ i ≤ m, u i ∈ S) → profit β ε v ω u m ≤ 0) :
    ∀ i < n, fee β ε v (p i) (p (i+1)) <
      |edge ω (p i) (p (i+1))| + cap β v (p i) + cap β v (p (i+1)) := by
  intro i hi
  refine profit_cut h hi (hm i hi p fun j hj => hp j (hj.trans hi.le))
    (hm _ (by omega) _ ?_)
  intro j hj
  exact hp _ (by omega)

end UniqueCFT.Rigidity.Chain.Tariff
end
