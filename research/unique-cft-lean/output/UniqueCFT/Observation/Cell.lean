module

public import UniqueCFT.Analysis.ObservationError

/-! Finite data for a layered observation estimate. Each cell records
covariances already divided by twice the deformation parameter. All data
are scalars so the inequalities also apply after taking a microscopic limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

/-- The parameters needed to sum the estimates. The inner fluctuation
exponent is β, the mixing exponent is q, and η is their common gain. -/
structure Scale where
  N : ℝ
  M : ℝ
  L : ℝ
  h : ℝ
  q : ℝ
  η : ℝ
  β : ℝ
  δ : ℝ
  j : ℕ
  hM : 1 ≤ M
  hMN : M ≤ N
  hL : 1 ≤ L
  hh : 0 < h
  hq : 1 < q
  hδ : 0 ≤ δ
  hη : η ≤ 1
  hmix : 1 + η ≤ q
  hinner : 2 + η ≤ β

/-- Contributions before screening, after localization, and after replacing
the two local deformation parameters by opposite multiples of the cell width. -/
structure Cell where
  raw : ℝ
  localized : ℝ
  corrected : ℝ

/-- A finite family of cells in one class of a layer. -/
structure Block where
  size : ℕ
  cell : Fin size → Cell

/-- The ordinary and exceptional cells of one layer. Only ordinary cells
receive the extra power from reflection. -/
structure Layer where
  ordinary : Block
  exceptional : Block

/-- Total contribution of a block, before either local replacement. -/
def Block.total (A : Block) : ℝ := ∑ i, (A.cell i).raw

/-- Total contribution of one layer. -/
def Layer.total (A : Layer) : ℝ := A.ordinary.total + A.exceptional.total

namespace Scale

variable (s : Scale)

theorem hN : 1 ≤ s.N := s.hM.trans s.hMN
theorem N_pos : 0 < s.N := zero_lt_one.trans_le s.hN
theorem M_pos : 0 < s.M := zero_lt_one.trans_le s.hM
theorem L_pos : 0 < s.L := zero_lt_one.trans_le s.hL

/-- Localization radius in units of the layer radius. -/
def ratio : ℝ := s.M / s.N

theorem ratio_pos : 0 < s.ratio := div_pos s.M_pos s.N_pos
theorem ratio_le_one : s.ratio ≤ 1 := (div_le_one s.N_pos).mpr s.hMN

/-- Right-hand side for the limiting deformation estimate. -/
def error : ℝ := observationError s.q s.η s.δ s.j s.N s.M s.L s.h

theorem error_nonneg : 0 ≤ s.error :=
  observationError_nonneg s.hN s.M_pos.le s.hL s.hh.le

/-- One-cell screening cost after division by the deformation parameter. -/
def screen : ℝ := s.M ^ (-(s.j : ℝ)) / s.h

/-- One-cell deformation error with the local Hölder loss retained. -/
def correction (d : ℝ) : ℝ :=
  s.M ^ 5 * (d / s.N * s.L * s.h ^ 2) ^ (1 - s.δ) / s.h

/-- One-cell size of the corrected observable. The cell width at radius
d is d/N. This quantity precedes the decorrelation gain. -/
def strength (d : ℝ) : ℝ :=
  s.M ^ 5 * (d / s.N) ^ (1 - s.δ) * s.h ^ (-s.δ)

/-- Local screening and local deformation are bounded separately. -/
def ControlledReplacement (B d : ℝ) (z : Cell) : Prop :=
  |z.raw - z.localized| ≤ B * s.screen ∧
  |z.localized - z.corrected| ≤ B * s.correction d

/-- The innermost ball may overlap the cell. Each other summand is
controlled at its own radius u. The reflection gain is σ = 1 or 0. -/
def ControlledCore (B σ : ℝ) (z : Cell) : Prop :=
  ∃ (k : ℕ) (u w : Fin k → ℝ) (inner : ℝ),
    z.corrected = inner + ∑ i, w i ∧
    (k : ℝ) + 1 ≤ B * (1 + Real.log s.N) ∧
    |inner| ≤ B * s.strength 1 * s.ratio ^ s.β ∧
    ∀ i, s.ratio ≤ u i ∧ u i ≤ 1 ∧
      |w i| ≤ B * s.strength 1 * ((s.ratio / u i) ^ (s.q + σ) * (u i) ^ s.β)

/-- The two-box gain for cells outside the core. -/
def ControlledOuter (B σ d : ℝ) (z : Cell) : Prop :=
  |z.corrected| ≤ B * s.strength d * s.ratio ^ (s.q + σ) * d ^ (-s.q)

end Scale
end UniqueCFT.Observation
end
