module

public import UniqueCFT.Lattice.Loop.Splice.Tail
public import UniqueCFT.Lattice.Repair.First
public import UniqueCFT.Entropy.Repair.Warp.Reading
public import UniqueCFT.Entropy.Repair.Warp.Truncate
public import UniqueCFT.Entropy.Repair.Free

/-! Both sides of the physical exchange are controlled with a common
lattice threshold. The cutoff is chosen before the two angular
parameters and independently of the choice of the two larger wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Filter Sweep Sweep.Anchor Sweep.Splice QFTModel.Ising3D
open Geometry.RepairRadius
open BackPlace (radius Controls)

variable {N : ℕ → ℝ} {ε : ℝ}

theorem exchange_bound (ν : CriticalState) (hN : Tendsto N atTop atTop) (hp : ∀ n, 0 < N n)
    (he : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ᶠ n in atTop,
      ∀ {g g₀ : Bend} {β b ρ d L₁ L : ℝ}, Controls g β b ρ → g.X ≤ 1024*g.d →
        64*g.X^2 ≤ ρ*g.d → g₀.d ≤ g.d → g.T ≤ g₀.T → 0 < d → d ≤ g.d/100 →
        20 ≤ L₁ → L₀+10 ≤ L →
        exchange (planeEntropy ν) (magnify (N n) (active g)) (magnify (N n) (first g))
            (magnify (N n) (last g ρ)) <
          Curve.reading (planeEntropy ν) (N n) (ball 0 (small (1/1000)))
            (tail g₀ (small (1/1000)) (bentWidth (1/1000) b) L₁)
            (head g₀ (small (1/1000)) (bentWidth (1/1000) b)) +
          Curve.reading (planeEntropy ν) (N n) (Inward.ground (radius g ρ) b 10000 d L)
            (Inward.right (radius g ρ) b 10000 d) (Inward.left (radius g ρ) b 10000 d L) + ε := by
  obtain ⟨L₀,hL,ht⟩ := tail_average ν hN hp (window_ball 0 12) (window_ball 0 12) he
  have hi : ball (0:ℂ) 12 ⊆ ball 0 L₀ := subset_union_right.trans hL
  have hl : 0 < L₀ := by
    simpa using mem_ball_zero_iff.mp (hi (mem_ball_self (by norm_num)))
  refine ⟨L₀,hl,?_⟩
  filter_upwards [ht] with n hn g g₀ β b ρ d L₁ L h hw hd hg hT h₀ hs h₁ h₂
  have hm := planeEntropy_submodular ν
  have ht' := planeEntropy_translation ν
  refine (truncate h hi (S := planeEntropy ν) (regionEntropy_exteriorMonotone (planeLaw ν))
    (planeEntropy_empty ν) (hp n)).trans_lt ?_
  have hf := rest_free g b ρ L₀
  exact add_lt_add_of_le_of_lt (add_le_add
    (first_le h hw hd hg hT h₁ hm ht' (hp n))
    (last_le h h₀ hs (rest_window h L₀) (hf.trans sdiff_subset)
      ((image_mono hf).trans (back_rest h hw hd)) hl sdiff_subset h₂ hm ht' (hp n))) hn

end UniqueCFT.Entropy.Repair.Warp
end
