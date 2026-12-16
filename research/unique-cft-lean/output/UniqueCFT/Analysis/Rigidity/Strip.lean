module

public import UniqueCFT.Analysis.Rigidity.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare two polygonal paths with the same origin. Each strip
cell uses two triangles based at opposite vertices, so its error
contains the product of the two side lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Set Filter Finset
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ω : Form E}

def work (ω : Form E) (p : ℕ → E) (n : ℕ) :=
  ∑ i ∈ range n, edge ω (p i) (p (i+1))

theorem work_le {n : ℕ} (hn : 0 < n) {p : ℕ → E} {a b : ℝ}
    (ha : 0 ≤ a) (hw : ∀ i ≤ n, ‖ω (p i)‖ ≤ a)
    (hp : ∀ i < n, ‖p (i+1) - p i‖ ≤ b/n) :
    |work ω p n| ≤ a*b := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _
    (fun i => |edge ω (p i) (p (i+1))|) (a * (b/n)) ?_).trans_eq ?_)
  · intro i hi
    have h := mem_range.mp hi
    exact (edge_le ω (hw i h.le) (hw _ h)).trans (mul_le_mul_of_nonneg_left (hp _ h) ha)
  · rw [card_range,nsmul_eq_mul,mul_left_comm,mul_div_cancel₀ _ (by positivity)]

private theorem cell_le {A B C : ℝ} {a b c d : E}
    (hu : |edge ω a b + edge ω b c + edge ω c a| ≤ A*B*C)
    (hv : |edge ω d c + edge ω c b + edge ω b d| ≤ A*B*C) :
    |(edge ω b d - edge ω a c) - (edge ω c d - edge ω a b)| ≤ 2*A*B*C := by
  have h := (abs_add_le _ _).trans (add_le_add hu hv)
  rw [edge_swap ω a c,edge_swap ω c d,edge_swap ω b c] at h
  convert h using 2 <;> ring

theorem strip_le {a b : ℕ → E} {n : ℕ} (hn : 0 < n) {A B L : ℝ}
    (ha : a 0 = b 0)
    (hu : ∀ i < n, |edge ω (a i) (b i) + edge ω (b i) (a (i+1)) +
      edge ω (a (i+1)) (a i)| ≤ A*B*(L/n))
    (hv : ∀ i < n, |edge ω (b (i+1)) (a (i+1)) + edge ω (a (i+1)) (b i) +
      edge ω (b i) (b (i+1))| ≤ A*B*(L/n)) :
    |work ω b n - work ω a n - edge ω (a n) (b n)| ≤ 2*A*B*L := by
  let p i := edge ω (a i) (b i)
  have hz : p 0 = 0 := by rw [show p 0 = edge ω (a 0) (b 0) from rfl,ha,edge_self]
  have ht : edge ω (a n) (b n) = ∑ i ∈ range n, (p (i+1)-p i) := by
    rw [sum_range_sub,hz,sub_zero]
  rw [work,work,← sum_sub_distrib,ht,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2*A*B*(L/n)) ?_).trans_eq ?_)
  · intro i hi
    exact cell_le (hu i (mem_range.mp hi)) (hv i (mem_range.mp hi))
  · rw [card_range,nsmul_eq_mul,mul_left_comm,mul_div_cancel₀ _ (by positivity)]

end UniqueCFT.Rigidity
end
