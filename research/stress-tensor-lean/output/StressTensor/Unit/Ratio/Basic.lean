module

public import StressTensor.Unit.Width
public import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! The physical width h is selected before the lattice resolution R.
In particular the lower cutoff on R may depend on h. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit.Ratio

open Filter
open scoped Topology

/-- One exterior channel, before multiplying by the number of lattice
sites per unit of physical volume. -/
def Estimate (s : ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ → ℝ) (ω δ τ : ℝ) (N : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ R : ℝ in atTop,
    ∀ t : ℝ, s h R * h ^ (-ω) ≤ t →
      E h R t ≤ C * ((s h R * h ^ (-ω) / t) ^ (3 + δ) * s h R ^ (-3 : ℝ) +
        ((h ^ (-ω)) ^ (3 - (N : ℝ)) + s h R ^ (-τ)) * t ^ (-3 : ℝ))

/-- At each fixed h the width diverges, but is eventually at most 2hR. -/
def Width (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), Tendsto (s h) atTop atTop ∧
    ∀ᶠ R : ℝ in atTop, s h R ≤ 2 * (h * R)

theorem odd_width : Width (fun h R => (oddWidth (h * R) : ℝ)) := by
  filter_upwards [self_mem_nhdsWithin] with h hh
  have ht : Tendsto (fun R : ℝ => h * R) atTop atTop :=
    tendsto_id.const_mul_atTop (show 0 < h from hh)
  constructor
  · refine tendsto_atTop.2 fun n => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 0),
      ht.eventually (eventually_ge_atTop (n + 1))] with R hR hR'
    have hb := (abs_le.mp (oddWidth_distance hR)).1
    linarith only [hb, hR']
  · filter_upwards [ht.eventually (eventually_ge_atTop 1)] with R hR
    have hb := (abs_le.mp (oddWidth_distance (zero_le_one.trans hR))).2
    linarith only [hb, hR]

theorem small_power {p : ℝ} (hp : 0 < p) :
    Tendsto (fun h : ℝ => h ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [Real.zero_rpow hp.ne'] using h.rpow_const (p := p) (Or.inr hp.le)

theorem invert :
    Tendsto (fun x : ℝ × ℝ => (x.1, x.2⁻¹)) ((𝓝[>] 0).curry (𝓝[>] 0))
      ((𝓝[>] 0).curry atTop) := by
  intro U hU
  rw [mem_map, mem_curry_iff]
  rw [mem_curry_iff] at hU
  exact hU.mono fun _ hh => tendsto_inv_nhdsGT_zero.eventually hh

end StressTensor.Unit.Ratio
end
