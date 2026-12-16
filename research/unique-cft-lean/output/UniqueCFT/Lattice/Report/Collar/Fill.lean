module

public import UniqueCFT.Lattice.Report.Collar.Seam
import Mathlib.Tactic.Linarith

/-! Fix the target error first. All sufficiently small positive
retreat widths work, uniformly over all fine enough meshes, common
pinnings and compatible exterior histories. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped Topology

/-- The hard spins may include arbitrary sites in addition to the
specified translates. The common inner weight may include reports. -/
def Fills (ν : CriticalState) (s η : ℝ) : Prop :=
  ∀ {a r : ℝ} {D : ℕ} {A S T : Finset Site}
    {p F X Y : SpinConfiguration → ℝ},
    0 < a → a * (D : ℝ) = 1 → a ≤ s → 0 < r → 1/2 - 3*s ≤ r →
    ∀ w : Pattern A,
    (∀ z : Site, latticeRadius z = 2 → Grid.translate (D • z) (Annulus.core r a) ⊆ A) →
    (∀ i ∈ S, 2 * latticeRadius i ≤ 3*D) →
    (∀ i ∈ T, 5*D ≤ 2 * latticeRadius i) →
    SpinLocal S p → SpinLocal S F → SpinLocal T X → SpinLocal T Y →
    (∀ σ, 0 ≤ p σ) → (∀ σ, |F σ| ≤ 1) → (∀ σ, 0 ≤ X σ) → (∀ σ, 0 ≤ Y σ) →
    0 < (∫ σ in cylinder w, p σ * X σ ∂ν.val.toMeasure) →
    0 < (∫ σ in cylinder w, p σ * Y σ ∂ν.val.toMeasure) →
    |givenPins ν w (fun σ => p σ * X σ) F -
      givenPins ν w (fun σ => p σ * Y σ) F| ≤ η

theorem eventually_fills (ν : CriticalState) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Fills ν s η := by
  obtain ⟨u⟩ := Narrow.exists_power ν
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hh : Tendsto (fun s => seamCost u s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    u.tendsto_cost ht 11250 (1/2)
  filter_upwards [ht.eventually_le_const zero_lt_one, hh.eventually_le_const (half_pos hη),
    u.eventually_small ht (by norm_num : (0 : ℝ) < 1/2)] with s hs hc hb
  intro a r D A S T p F X Y ha hd has hr hr' w hpin hi hj lp lf lx ly hp hf hx hy hx' hy'
  exact (seam_estimate ν u ha hd has hs hb hr hr' w hpin hi hj lp lf lx ly hp hf hx hy
    hx' hy').trans (by linarith only [hc])

end UniqueCFT.Report.Collar
end
