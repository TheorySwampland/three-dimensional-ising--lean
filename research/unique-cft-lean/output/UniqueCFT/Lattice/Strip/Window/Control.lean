module

public import UniqueCFT.Lattice.Strip.Window.Pair
public import UniqueCFT.Lattice.PlaneRectangle

/-! Uniform information bounds for moving windows.
The rotation, translation and position may all depend on the scale.
Only the aspect ratio relative to the gap must stay bounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep Entropy.Partition Mutual QFTModel.Ising3D

variable {C d₀ R : ℝ} {p : Pair} {P : ℕ → Pair}

/-- A rectangle shields one region from the other. The gap must exceed
`d₀`, and `R` bounds the ratio of the long side to the gap. -/
def Pair.Separated (p : Pair) (d₀ R : ℝ) : Prop :=
  ∃ (ω : Circle × ℂ) (x y l t d : ℝ), 0 ≤ l ∧ 0 ≤ t ∧ 0 < max l t ∧ 0 < d ∧ d₀ ≤ d ∧
    max l t / d ≤ R ∧ (∀ i ∈ p.first, InRectangle x y l t (position ω i)) ∧
      (∀ i ∈ p.second, Outside x y l t d (position ω i))

theorem Pair.Separated.productBound (hp : p.Separated d₀ R)
    (hC : 0 ≤ C) (h : PlaneRectangleDomination C d₀) :
    ∀ᶠ m in atTop, ProductBound (p.joint m) (Real.exp (C * (1 + R))) := by
  obtain ⟨ω, x, y, l, t, d, hl, ht, hm, hd, hd₀, hR, hP, hQ⟩ := hp
  filter_upwards [p.eventually_fits, h ω x y l t d hl ht hm hd hd₀] with m hfit hh
  have h₁ : p.first ⊆ planeBox m \ ∅ := by
    rw [Finset.sdiff_empty]
    exact Finset.subset_union_left.trans hfit
  have h₂ : p.second ⊆ planeBox m \ ∅ := by
    rw [Finset.sdiff_empty]
    exact Finset.subset_union_right.trans hfit
  have hu := hh (Finset.empty_subset _) h₁ h₂ p.disjoint hP hQ (fun _ => false)
  rw [planePinnedLaw_eq, pinned_empty, Finset.sdiff_empty] at hu
  exact hu.mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add le_rfl hR) hC))

theorem Pair.Separated.cost_le (hp : p.Separated d₀ R) (ν : CriticalState)
    (hC : 0 ≤ C) (h : PlaneRectangleDomination C d₀) :
    p.cost ν ≤ C * (1 + R) := by
  have hh := p.cost_le ν (hp.productBound hC h)
  rwa [Real.log_exp] at hh

theorem controlled_of_separated (hC : 0 ≤ C) (h : PlaneRectangleDomination C d₀)
    (hp : ∀ᶠ n in atTop, (P n).Separated d₀ R) : Controlled P (Real.exp (C * (1 + R))) :=
  hp.mono fun _ hn => hn.productBound hC h

theorem exists_controlled (ν : CriticalState)
    (hp : ∀ d₀ : ℝ, 0 < d₀ → ∀ᶠ n in atTop, (P n).Separated d₀ R) :
    ∃ C, Controlled P C := by
  obtain ⟨_, _, hC, hd, h⟩ := exists_planeRectangleDomination ν
  exact ⟨_, controlled_of_separated hC.le h (hp _ hd)⟩

end UniqueCFT.StripWindow
end
