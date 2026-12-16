module

public import UniqueCFT.Model.RowSpeed
public import UniqueCFT.Conformal.Modular.Table.Tile.Cone
public import UniqueCFT.Entropy.Pulse.RowFamily
public import UniqueCFT.Entropy.Pulse.Stages
public import UniqueCFT.Entropy.FiniteArm.Physical

/-! The two limits at a fixed pulse speed use one signed price.
The ordinary cap bound upgrades the tested costs for the disk row.
A marked cap bound on the same data gives a tile level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Sweep Filter
open UniqueCFT.Modular.Table UniqueCFT.Modular.Inclusion
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H}
    {R h τ k b : ℝ} {s : Speed R h τ k} {r : RailSchedule N Ω R} {v : Vacuum Ω}

theorem costs_of_guard (ht : Tile.Tested r v s)
    (hb : limsup (Path.capRate (r.scale v s).signed h) atTop ≤ b) :
    ∃ d : Costs N Ω R h τ k b, d.signed = (r.scale v s).signed := by
  obtain ⟨_, d, hd⟩ := ht.costs
  rw [← hd] at hb
  exact ⟨⟨d.signed, d.openings, d.extend, d.coarse, d.flat_zero, hb⟩, hd⟩

/-- The ordinary and marked cap prices need the same upper bound
at each speed. Only the ordinary price uses a limsup over all lengths. -/
structure RowScale (r : RailSchedule N Ω R) (v : Vacuum Ω) (τ k b : ℝ) where
  positive : 0 < k
  step : ℕ → ℝ
  error : ℕ → ℝ
  multiplier : ℝ
  factor : 0 < multiplier
  small : Tendsto step atTop (𝓝[>] 0)
  negligible : Tendsto (fun j => error j / step j) atTop (𝓝 0)
  data : ∀ᶠ j in atTop, ∃ s : Speed R (step j) τ k,
    Tile.Tested r v s ∧
    limsup (Path.capRate (r.scale v s).signed (step j)) atTop ≤ b ∧
    (∀ B f, Tile.Modified r v s B f b) ∧
    Path.Short (Tile.entries N Ω R (step j) τ k) (r.scale v s).signed
      (Tile.flatCost N Ω R) (multiplier * step j) (error j)

namespace RowScale

variable (p : RowScale r v τ k b)

/-- The true contact schedule reads a constant cap sequence. -/
def family : Family N Ω R τ k b where
  lower := p.data.exists.choose_spec.choose.shoulder
  upper := p.data.exists.choose_spec.choose.short
  multiplier := p.multiplier
  positive := p.factor
  step := p.step
  cap := fun _ => b
  error := p.error
  small := p.small
  cap_limit := tendsto_const_nhds
  negligible := p.negligible
  cuts := by
    filter_upwards [p.data] with j hj
    obtain ⟨_, ht, _⟩ := hj
    obtain ⟨_, hd⟩ := ht.seam
    exact hd.cuts.realizes v
  costs := by
    filter_upwards [p.data] with j hj
    obtain ⟨s, ht, hb, _, hs⟩ := hj
    obtain ⟨d, hd⟩ := costs_of_guard ht hb
    exact ⟨d, by rw [hd]; exact hs⟩

/-- The tile does not change the speed, step sizes, or period error. -/
def level (B : ℝ) (f : Profile) : Tile.Level r v B f τ k b where
  positive := p.positive
  step := p.step
  cap := fun _ => b
  error := p.error
  multiplier := p.multiplier
  factor := p.factor
  small := p.small
  negligible := p.negligible
  cap_limit := tendsto_const_nhds
  data := by
    filter_upwards [p.data] with j hj
    obtain ⟨s, ht, _, hm, hs⟩ := hj
    exact ⟨s, ht, hm B f, hs⟩

end RowScale

end UniqueCFT.Entropy.Pulse
end
