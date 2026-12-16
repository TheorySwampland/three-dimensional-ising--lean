module

public import UniqueCFT.Analysis.Rigidity.Velocity.Halfspace
import Mathlib.Tactic.Linarith

/-! Tests by convex piecewise affine functions. Any active slope
at each vertex is allowed, even with ties and repeated vertices.
Allowing the zero slope with zero offset absorbs the radial terms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℕ → E) (q : ι → E) (c : ι → ℝ) (j : ℕ → ι) {n : ℕ}

def Active (n : ℕ) : Prop :=
  ∀ i ≤ n, ∀ k, ⟪q k,p i⟫ + c k ≤ ⟪q (j i),p i⟫ + c (j i)

variable {p q c j}

theorem Active.mono (h : Active p q c j n) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    0 ≤ ⟪p k - p i, q (j k) - q (j i)⟫ := by
  rw [real_inner_comm,inner_sub_left,inner_sub_right,inner_sub_right]
  linarith only [h i hi (j k),h k hk (j i)]

theorem Active.pos (h : Active p q c j n) (hc : ∀ k, c k ≤ 0)
    {k : ι} (hq : q k = 0) (hk : c k = 0) {i : ℕ} (hi : i ≤ n) :
    0 ≤ ⟪p i, q (j i)⟫ := by
  have hh := h i hi k
  rw [hq,hk,inner_zero_left] at hh
  rw [real_inner_comm]
  linarith only [hh,hc (j i)]

variable [FiniteDimensional ℝ E] (F : E → ℝ) (b a : ℕ → ℝ) {l : ℕ → ℝ}
    (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i)

include hl hℓ

theorem Active.test (h : Active p q c j n) :
    (∑ i ∈ range (n+1), ⟪b i • gradient F (p i) + a i • p i,q (j i)⟫) ≤
      ∑ i ∈ range (n+1), ‖force F p l b a i‖ * ‖q (j i)‖ :=
  test_mono F p b a hl hℓ _ fun _ hi => h.mono hi.le hi

theorem Active.gradient (h : Active p q c j n) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ k, c k ≤ 0) {k : ι} (hq : q k = 0) (hk : c k = 0) :
    (∑ i ∈ range (n+1), b i * ⟪gradient F (p i),q (j i)⟫) ≤
      ∑ i ∈ range (n+1), ‖force F p l b a i‖ * ‖q (j i)‖ := by
  refine le_trans (sum_le_sum fun i hi => ?_) (h.test F b a hl hℓ)
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact le_add_of_nonneg_right (mul_nonneg (ha i)
    (h.pos hc hq hk (Nat.le_of_lt_succ (mem_range.mp hi))))

end UniqueCFT.Rigidity.Velocity
end
