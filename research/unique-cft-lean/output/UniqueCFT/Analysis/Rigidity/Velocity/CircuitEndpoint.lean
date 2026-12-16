module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpan
public import Mathlib.Data.Finset.Max

/-! Occupied endpoints of a nonempty family and exact transport costs
for a balanced packet. The reference point has no effect when the
net charge vanishes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n a b : ℕ} {d : ℕ → ℝ} {z : ι → ℕ} {w : ι → ℝ} {v : ι → E}

theorem exists_span (hz : ∀ i, z i ≤ n) (hw : w ≠ 0) :
    ∃ a b, a ≤ b ∧ b ≤ n ∧ Span z w a b := by
  let s := univ.filter fun i => w i ≠ 0
  have hs : s.Nonempty := by
    by_contra he
    apply hw
    ext i
    by_contra hi
    exact he ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hl⟩ := exists_min_image s z hs
  obtain ⟨j,hj,hr⟩ := exists_max_image s z hs
  refine ⟨z i,z j,hl _ hj,hz j,?_,⟨i,(mem_filter.mp hi).2,rfl⟩,
    ⟨j,(mem_filter.mp hj).2,rfl⟩⟩
  intro t ht
  have hm : t ∈ s := mem_filter.mpr ⟨mem_univ _,ht⟩
  exact ⟨hl t hm,hr t hm⟩

theorem net_zero (v : ι → E) : net v 0 = 0 := by simp [net]

theorem flow_zero (z : ι → ℕ) (v : ι → E) (k : ℕ) : flow z v 0 k = 0 := by simp [flow]

theorem move_zero (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (a : ℕ) :
    move d n z v 0 a = 0 := by simp [move,net_zero,flow_zero]

theorem cost_zero (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) :
    cost d n z v 0 = 0 := by simp [cost,flow_zero]

theorem move_of_net (h : net v w = 0) : move d n z v w a = cost d n z v w := by
  simp only [move,cost,h,ite_self,sub_zero]

theorem fund_of_net (h : net v w = 0) : fund d n z v w a b = cost d n z v w := by
  rw [fund,move_of_net h,h,norm_zero,mul_zero,add_zero]

end UniqueCFT.Rigidity.Velocity.Circuit
end
