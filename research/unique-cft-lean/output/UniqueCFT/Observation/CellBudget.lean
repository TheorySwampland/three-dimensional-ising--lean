module

public import UniqueCFT.Observation.CellLimitTable

/-! Constants for a family of observation windows. The chosen table
constant depends on the limiting exponents and on bounds uniform in the
windows. In particular it never depends on a microscopic tolerance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter Tiling Tiling.MaskedContrast

/-- The estimates used to compare two global densities and to replace a
cell can share an upper bound. The local moments, strength of spatial
mixing and minimum separation are retained separately. -/
structure GridConstant where
  likelihood : ℝ
  contrast : ℝ
  ball : ℝ
  mixing : ℝ
  separation : ℝ
  mixing_nonneg : 0 ≤ mixing
  separation_ge : 1 ≤ separation

namespace GridConstant

variable (c : GridConstant)

/-- A strict enlargement of the limiting contrast estimate. -/
def contrastBound : ℝ := max 0 c.contrast + 1

/-- Consecutive balls contribute the factor 1 + 2^β for each shell. -/
def testBound (β : ℝ) : ℝ := max 0 (c.ball * (1 + (2 : ℝ) ^ β)) + 1

/-- A common constant covering the deterministic geometric counts and
all error terms, chosen before the four lengths N, M, L and h. -/
def tableBound (β : ℝ) : ℝ :=
  max (max 960 (c.likelihood + 1))
    (max (max (c.contrastBound * c.testBound β * (2 * c.separation) ^ β)
      (c.mixing * c.contrastBound * c.testBound β))
      (max (c.mixing * c.contrastBound) (layerCountFactor + 1)))

theorem tableBound_ge (β : ℝ) : 960 ≤ c.tableBound β :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem likelihood_lt (β : ℝ) : c.likelihood < c.tableBound β :=
  (lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_left _ _))

theorem contrast_lt : c.contrast < c.contrastBound :=
  (le_max_right _ _).trans_lt (lt_add_one _)

theorem ball_lt (β : ℝ) : c.ball * (1 + (2 : ℝ) ^ β) < c.testBound β :=
  (le_max_right _ _).trans_lt (lt_add_one _)

theorem budget (s : Scale) (hβ : 0 ≤ s.β) :
    MomentBudget s (c.tableBound s.β) c.contrastBound (c.testBound s.β) c.mixing c.separation :=
  ⟨(le_max_left _ _).trans_lt (lt_add_one _), (le_max_left _ _).trans_lt (lt_add_one _),
    c.mixing_nonneg, c.separation_ge, hβ,
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end GridConstant

/-- Realization of one window by a family of microscopic observations.
The index may be a subsequence, a product filter, or an iterated limit.
No data for this window are required to be compatible with another one. -/
structure GridWitness (s : Scale) (c : GridConstant) (Q : ℝ) where
  N : ℕ
  M : ℕ
  K : ℕ
  mesh : s.N = N
  width : s.M = M
  radius : layerRadius K = s.L
  ι : Type
  l : Filter ι
  [nontrivial : l.NeBot]
  Ω : ι → Type
  X : ι → Type
  [inputSpace : ∀ i, MeasurableSpace (Ω i)]
  [reportSpace : ∀ i, MeasurableSpace (X i)]
  μ : ∀ i, Measure (Ω i)
  [probability : ∀ i, IsProbabilityMeasure (μ i)]
  D : ∀ i, MaskedContrast N M K (Ω i)
  Γ : ∀ i, Measure (X i)
  u : ∀ i, X i → ℝ
  v : ∀ i, X i → ℝ
  w : ∀ i, X i → ℝ
  f : ∀ i, X i → ℝ
  Y : ∀ i, Ω i → X i
  G : ∀ i, Position → ℝ → Ω i → ℝ
  density : LimDensity s l μ D Γ u v w f Y c.likelihood Q
  replacement : LimReplacement s l μ D c.likelihood
  moment : LimGridMoment s l μ D (fun i => f i ∘ Y i) G c.contrast c.ball
  mixing : ∀ᶠ i in l, (D i).GridMixing s (μ i) (f i ∘ Y i) (G i) c.mixing c.separation

/-- The table constant is the same for every realization at a given β. -/
theorem GridWitness.exists_table {s : Scale} {c : GridConstant} {Q : ℝ}
    (d : GridWitness s c Q) (hβ : 0 ≤ s.β) :
    ∀ τ : ℝ, 0 < τ → ∃ T : Table, s.ControlledTable (c.tableBound s.β) τ Q T := by
  let := d.nontrivial
  let := d.inputSpace
  let := d.reportSpace
  let := d.probability
  exact exists_controlledTable_of_limit d.mesh d.width d.radius (c.tableBound_ge _)
    (c.budget s hβ) (c.likelihood_lt _) c.contrast_lt (c.ball_lt _)
    d.density d.replacement d.moment d.mixing

end UniqueCFT.Observation
end
