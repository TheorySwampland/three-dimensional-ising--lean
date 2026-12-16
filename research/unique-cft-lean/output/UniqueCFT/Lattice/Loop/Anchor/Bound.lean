module

public import UniqueCFT.Lattice.Loop.Anchor.Limit
public import UniqueCFT.Entropy.Strip.Ceiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded aspect ratio suffices uniformly over every scale and
every allowed pair of conditioning sets. Small rectangles are paid by
a single-site bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Layout

open Set MeasureTheory QFTModel.Ising3D

variable (ν : CriticalState) {A B D : Set ℂ} {C d₀ K : ℝ} {g : Layout}

private theorem envelope (hl : g.L ≤ K) : g.box ⊆ strip K (-K) K := by
  intro z hz
  simp only [mem_strip,abs_lt]
  have ht := g.length
  have hx := g.wide
  have hr := g.radius
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
  constructor <;> constructor <;> linarith

private theorem bounded (ha : Window A) (hl : g.L ≤ K) (hi : A ⊆ g.box) :
    average (planeEntropy ν) A ≤ volume.real (strip K (-K) K) * Real.log 2 :=
  (average_le_area (planeEntropy_siteBound ν) (planeEntropy_empty ν) ha).trans
    (mul_le_mul_of_nonneg_right
      (measureReal_mono (hi.trans (envelope hl)) (window_strip _ _ _).bounded.measure_lt_top.ne)
      (Real.log_nonneg (by norm_num)))

theorem Junction.small (p : g.Junction A B D)
    (ha : Window A) (hb : Window B) (hd : Window D) (hl : g.L ≤ K) :
    exchange (planeEntropy ν) A B D ≤ 2 * (volume.real (strip K (-K) K) * Real.log 2) := by
  have h₁ := bounded ν (ha.union hb) hl p.lower.inside
  have h₂ := bounded ν (g.window_flip (ha.union hd)) hl p.upper.inside
  rw [g.rev_average (planeEntropy_translation ν) (ha.union hd)] at h₂
  rw [exchange]
  linarith only [h₁,h₂,average_nonneg (planeEntropy_nonneg ν) B,average_nonneg (planeEntropy_nonneg ν) D]

theorem uniform (K : ℝ) (hk : 0 ≤ K) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ g : Layout, g.L ≤ K * g.δ →
      ∀ A B D : Set ℂ, g.Junction A B D → Window A → Window B → Window D →
      exchange (planeEntropy ν) A B D ≤ E + 2*excess (planeEntropy ν) g.d g.L := by
  obtain ⟨C,d₀,hC,_,h⟩ := exists_planeRectangleDomination ν
  let J := 2 * (volume.real (strip (K*d₀) (-(K*d₀)) (K*d₀)) * Real.log 2)
  have hj : 0 ≤ J := mul_nonneg zero_le_two (mul_nonneg measureReal_nonneg (Real.log_nonneg (by norm_num)))
  refine ⟨max J (8*(C * (1+K))),hj.trans (le_max_left _ _),?_⟩
  intro g hg A B D p ha hb hd
  rcases le_total g.δ d₀ with he|he
  · exact (p.small ν ha hb hd (hg.trans (mul_le_mul_of_nonneg_left he hk))).trans
      ((le_max_left J _).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two
        (excess_nonneg (planeEntropy_submodular ν) (planeEntropy_translation ν)
          (planeEntropy_nonneg ν) g.d g.long.le))))
  rw [add_comm]
  exact (p.large ν ha hb hd h hC.le he).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((div_le_iff₀ g.pos).mpr hg)) hC.le)
        (by norm_num : (0 : ℝ) ≤ 8)).trans (le_max_right _ _)))

end UniqueCFT.Entropy.Sweep.Anchor.Layout
end
