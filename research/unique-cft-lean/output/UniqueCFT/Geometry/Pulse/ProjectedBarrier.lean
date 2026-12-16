module

public import UniqueCFT.Geometry.Pulse.Slice
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A causal segment ending on a spacelike graph cannot cross the
null-plane projection of an edge on that graph which is spacelike
to the initial point. The weighted sum of its two squared intervals
eliminates the unused null coordinate of the edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Set Wedge

variable {f : Slice} {x y z : Point}

private def gap (p q : Point) : ℝ :=
  (p.1 - q.1) * (p.2.2 - q.2.2) + (p.2.1 - q.2.1) ^ 2

theorem segment_separation {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ f.graph) (hz : z ∈ f.graph)
    (h : z.2 = (1 - t) • x.2 + t • y.2) (hxz : spacelike x z) :
    spacelike x y := by
  by_cases he : y = z
  · exact he.symm ▸ hxz
  have h₁ : 0 < gap x z := hxz
  have h₂ : 0 < gap y z := f.separate hy hz he
  have hs : 0 < (1 - t) * gap x z + t * gap y z := by
    rcases ht.1.eq_or_lt with ht' | ht'
    · simpa only [← ht', sub_zero, zero_mul, one_mul, add_zero] using h₁
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h₁.le)
      (mul_pos ht' h₂)
  have hw : (1 - t) * gap x z + t * gap y z = t * (1 - t) * gap x y := by
    simp only [gap, h, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  change 0 < gap x y
  rw [hw] at hs
  exact pos_of_mul_pos_right hs (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))

theorem projected_barrier (hy : y ∈ f.graph) (hxy : ¬spacelike x y)
    {m : ℝ × ℝ → ℝ} (hm : Continuous m) (hx : 0 < m x.2)
    (hedge : ∀ u, m u = 0 → ∃ z ∈ f.graph, z.2 = u ∧ spacelike x z) :
    0 < m y.2 := by
  by_contra! hn
  let F (t : ℝ) := m ((1-t) • x.2 + t • y.2)
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Icc (F 1) (F 0) from ⟨by simpa [F] using hn, by simpa [F] using hx.le⟩)
  obtain ⟨z, hz, hp, hs⟩ := hedge _ he
  exact hxy (segment_separation ht hy hz hp hs)

end UniqueCFT.Geometry.Pulse.Slice
end
