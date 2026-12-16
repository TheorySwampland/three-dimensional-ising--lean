module

public import UniqueCFT.Entropy.Partition.Far
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite upper partition bound for any arrangement of sites in the
plane. The constant is independent of the frame and the containing box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Partition.Layout

open Finset

variable (p : Layout) {ι : Type*} [DecidableEq ι] {U : Finset ι} {pos : ι → ℂ}
    {S : Finset ι → Finset ι → ℝ} {C d₀ : ℝ}

/-- All the costs for the n pairs of unmeasured blocks. -/
theorem blocks (h : p.Costs U S pos C) :
    Blocks U S (p.panel U pos (-p.G)) (p.panel U pos p.w) (p.pins U pos) p.n
      (p.block U pos (-p.G)) (p.block U pos p.w)
      (p.enlarged U pos (-p.G)) (p.enlarged U pos p.w)
      (C * (1 + p.L / p.G)) (3 * C) where
  cover_left := p.block_cover _ _ _
  cover_right := p.block_cover _ _ _
  left i _ := p.block_enlarged _ _ _ i
  right i _ := p.block_enlarged _ _ _ i
  disjoint i _ := p.enlarged_disjoint _ _ i
  previous _ hi := p.previous_cost U pos h hi
  far i hi := p.far_cost U pos h i hi

/-- Total allowance after summing the four kinds of separation estimates. -/
def allowance (C : ℝ) : ℝ := 16 * C * p.n * (1 + p.G / p.d + p.L / p.G)

theorem cost_le (hC : 0 ≤ C) :
    p.joints.card * (2 * (C * (1 + (p.G + 2 * p.d) / p.d)) +
      4 * (C * (1 + p.G / p.d))) +
    p.n * (C * (1 + p.L / p.G) + 3 * C) ≤ p.allowance C := by
  have hd := p.hd
  have hg := p.hG
  have hl := p.hL
  have hc : (p.joints.card : ℝ) ≤ p.n := Nat.cast_le.mpr p.joints_count
  refine (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans ?_
  rw [add_div, mul_div_cancel_right₀ _ hd.ne', allowance]
  have h₁ : 0 ≤ C * p.n := by positivity
  have h₂ : 0 ≤ C * p.n * (p.G / p.d) := by positivity
  have h₃ : 0 ≤ C * p.n * (p.L / p.G) := by positivity
  linarith only [h₁, h₂, h₃]

/-- Upper partition of two length-nL rectangles into enlarged pairs.
External measurements are made first, so the through-cut loss has no
contribution proportional to the number of sites along a touching edge. -/
theorem upper_of_costs (h : Law U S) (hC : 0 ≤ C) (hsep : p.Costs U S pos C) :
    info S ∅ (p.panel U pos (-p.G)) (p.panel U pos p.w) ≤
    ∑ i ∈ range p.n, info S ∅ (p.enlarged U pos (-p.G) i) (p.enlarged U pos p.w i) +
      p.allowance C := by
  have h₁ := p.guarded U pos hsep (t := -p.G) (u := p.w) (by simp) (Or.inl (by linarith))
  have h₂ := p.guarded U pos hsep (t := p.w) (u := -p.G) (by simp) (Or.inr (by linarith))
  exact (h.partition (p.panel_sub U pos _) (p.panel_sub U pos _)
    (p.panel_disjoint U pos) h₁ h₂ (p.blocks hsep)).trans
      (add_le_add le_rfl (p.cost_le hC))

theorem finite_upper (h : Law U S) (hC : 0 ≤ C) (hsep : SquareBound U S pos C d₀)
    (hd₀ : d₀ ≤ p.d) :
    info S ∅ (p.panel U pos (-p.G)) (p.panel U pos p.w) ≤
    ∑ i ∈ range p.n, info S ∅ (p.enlarged U pos (-p.G) i) (p.enlarged U pos p.w i) +
      p.allowance C := by
  exact p.upper_of_costs h hC (p.costs_of_uniform hsep hd₀)

end UniqueCFT.Entropy.Partition.Layout
end
