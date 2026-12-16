module

public import UniqueCFT.Lattice.Report.Cell
public import UniqueCFT.Lattice.Report.Reveal
public import UniqueCFT.Lattice.Report.Seam.Agreement
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! A ring of 98 coarse cells screens arbitrary common inner information
from either of two outer histories. Each ring cell can have its own
observation, including exact pinning of the whole cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D Filter Seam
open scoped Classical Topology

variable {ν : CriticalState} {D : ℕ} {a r s ε η : ℝ}
  {B C : Finset Site} {p f X Y : SpinConfiguration → ℝ} {K : Site → SpinConfiguration → ℝ}

/-- Uniform comparison on all common inner observations, including
hard pins, and arbitrary nonnegative weights in the two outer histories. -/
def ScreensRing (ν : CriticalState) (a r : ℝ) (D : ℕ) (ε η : ℝ) : Prop :=
  ∀ {B C : Finset Site} {p f X Y : SpinConfiguration → ℝ}
    {K : Site → SpinConfiguration → ℝ},
    (∀ z ∈ ring, CellFactor ν a r D z (K z) ε) →
    B ⊆ (box 1).biUnion (cell D) → (∀ i ∈ C, i ∉ (box 2).biUnion (cell D)) →
    SpinLocal B p → SpinLocal B f → SpinLocal C X → SpinLocal C Y →
    (∀ σ, 0 ≤ p σ) → (∀ σ, |f σ| ≤ 1) → (∀ σ, 0 ≤ X σ) → (∀ σ, 0 ≤ Y σ) →
    0 < (∫ σ, p σ * X σ * factors ring K σ ∂ν.val.toMeasure) →
    0 < (∫ σ, p σ * Y σ * factors ring K σ ∂ν.val.toMeasure) →
    |weightedMean ν (fun σ => p σ * X σ * factors ring K σ) f -
      weightedMean ν (fun σ => p σ * Y σ * factors ring K σ) f| ≤ η

theorem screensRing_of_fills (h : Collar.Fills ν s η)
    (ha : 0 < a) (hd : a * (D : ℝ) = 1) (has : a ≤ s)
    (hr : 0 < r) (hr' : 1 / 2 - 3 * s ≤ r) (he : 0 ≤ ε) (hη : 0 ≤ η) :
    ScreensRing ν a r D ε (98 * ε + η) := by
  intro B C p f X Y K hK hB hC lp lf lx ly hp hf hx hy hp' hq'
  choose! S hs hsub hl hn hm using hK
  have ht := compareOn h ha hd has hr hr' hs hB hC lp lf lx ly hp hf hx hy
  have hb := reveal_bound hsub (fun _ _ _ _ hij => cell_disjoint D hij)
    (disjoint_ring hB hC) hl hn hm (lp.product lx) (lp.product ly) lf
    (fun σ => mul_nonneg (hp σ) (hx σ)) (fun σ => mul_nonneg (hp σ) (hy σ))
    hf hp' hq' hη he ht
  simpa only [ring_card, Nat.cast_ofNat] using hb

/-- The retreat width is chosen before the sensor or lattice spacing. -/
theorem eventually_screensRing (ν : CriticalState) (hη : 0 < η) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ a > 0, ∀ D : ℕ, a * (D : ℝ) = 1 →
      a ≤ s → ∀ r > 0, 1 / 2 - 3 * s ≤ r → ScreensRing ν a r D (η / 196) η := by
  filter_upwards [Collar.eventually_fills ν (half_pos hη)] with s hs a ha D hd hb r hr hR
  have h : ScreensRing ν a r D (η / 196) (98 * (η / 196) + η / 2) :=
    screensRing_of_fills hs ha hd hb hr hR
    (show 0 ≤ η / 196 by positivity) (half_pos hη).le
  rwa [show 98 * (η / 196) + η / 2 = η by ring] at h

end UniqueCFT.Report
end
