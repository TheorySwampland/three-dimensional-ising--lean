module

public import StressTensor.Affine.Collision.Region
public import StressTensor.Affine.Posterior.Main
public import StressTensor.Affine.Posterior.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One choice of Gaussian dose works at every dyadic scale, every
resolution above threshold, every exterior mask and every bounded
exterior weight. Tilting the report law pays a factor two in dose. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision Overlap MeasureTheory Filter

universe u

/-- All geometric windows under all the tilted exterior laws required
by square-integral duality. -/
def WindowFamily (ν : CriticalState) (d Q : ℝ) (g : Geometry) (c K : ℝ) : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ (D : Finset Site) (b : Site → ℝ),
    (∀ i, b i ^ 2 ≤ d / varianceScale ν s) →
    ∀ (o : Site) (T : Finset ↥D) (m : Spread.Data ν D b s o g.s.l Q)
      {Y : Type u} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (U : Y → Space D),
      MeasurePreserving U ρ (Norm.outerLaw ν D b (Norm.patch D s g.s.l o) T) →
      ∀ w : Y → State D → ℝ, Reweight ν D b s g.s.l o U w →
      ∀ η : Measure Y, Posterior.Tilt η ρ → ∀ N : ℕ,
        g.Windows η (weights ν D b s g.s.l o U w) (field ν D s (Spread.site D s)) m.μ c K N

theorem eventually_scale {l : ℝ} (hl : 0 < l) :
    ∀ᶠ s : ℕ in atTop, 1 ≤ l * s := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / l))]
    with s hs
  exact (div_le_iff₀' hl).mp hs

theorem window_family (ν : CriticalState) {d γ Q W : ℝ} (hd : 0 < d) (hg : 0 < γ)
    (hscale : DoseBound ν γ) (hQ : 1 ≤ Q) (hW : 1 ≤ W) :
    ∃ c K δ : ℝ, 0 < c ∧ 1 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ g : Geometry, g.s.γ = γ → g.enlargement = W → g.s.l ≤ δ →
        WindowFamily.{u} ν d Q g c K := by
  obtain ⟨c₀, K, hc₀, hK, haux⟩ := Posterior.small_dose ν hd (show 0 < W + 2 by linarith)
  obtain ⟨c, δ, hc, hδ, hδ₁, hcal⟩ := Posterior.spread_dose ν hg hscale hQ hW hd hc₀
  have hroot : 1 ≤ Real.sqrt (4 * K) := Real.one_le_sqrt.mpr (by linarith)
  refine ⟨c / 2, 2 * Real.sqrt (4 * K), δ, by positivity, by linarith, hδ, hδ₁, ?_⟩
  intro g he hW' hl
  subst γ W
  filter_upwards [haux, eventually_scale hδ,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with s hs hδs hs₁
  intro D b hb o T m Y _ ρ _ U hu w hw η hη N
  have hs' : 1 ≤ (s : ℝ) := hs₁
  have window (a : ℝ) (ha : 0 < a) (hal : a ≤ g.s.l)
      (S : Set (Spread.Space D s)) (hS : MeasurableSet S)
      (hr : Region g.s.l g.enlargement a S) :
      Window η (weights ν D b s g.s.l o U w) (field ν D s (Spread.site D s))
        g.s.γ (c / 2) (2 * Real.sqrt (4 * K)) (m.μ.restrict S) a := by
    let q := dose g.s.γ c a
    let κ := m.μ.restrict S
    let k := max 1 (a * s)
    have hk : 1 ≤ k := le_max_left _ _
    have hk' : k ≤ s := max_le hs' (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (hal.trans g.s.small))
    have hq : 0 ≤ q := (dose_pos hc ha).le
    have hextra (i : Site) : extra ν κ q i ^ 2 ≤ c₀ / varianceScale ν k := by
      rw [extra_sq ν κ hq]
      exact hcal s a _ hs' hδs ha (hal.trans hl) (cellWeight_nonneg _ _ _)
        (GridData.magnetic m hS hd hs' hb i) (GridData.region_volume m hW hQ ha hr i)
    obtain ⟨x, hx⟩ := GridData.region_support m hW hS hr q
    have hK' := hs D b hb (Norm.patch D s g.s.l o) T k hk hk' x (extra ν κ q) hextra hx
    have hm := hw.posterior_measurable hu.measurable
    apply hη.window hm hw.posterior_nonneg hw.total
    exact Window.of_density hm hw.posterior_nonneg hw.total ha (field_integrable ν κ)
      (overlap_inner ν κ hq) (Posterior.reweight hu hw hK')
  apply g.windows_of_subsets
  · exact fun S hS => window g.s.l g.s.pos le_rfl S hS (Or.inl rfl)
  exact fun i z S hS hz => window _ (g.s.width_pos i) (width_le _ _) S hS (Or.inr ⟨z, hz⟩)

end StressTensor.Affine.Collision
end
