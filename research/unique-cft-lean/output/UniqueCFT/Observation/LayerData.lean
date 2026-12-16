module

public import UniqueCFT.Observation.Cell

/-! Finite observation tables. Keeping the two cell populations and their
per-cell bounds separate permits independent proofs of the geometric
counts, screening, local deformation and the reflection gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

/-- The full likelihood covariance is unscaled. Its boundary and all
cell contributions have already been divided by twice the parameter. -/
structure Table where
  covariance : ℝ
  boundary : ℝ
  core : Layer
  k : ℕ
  outer : Fin k → Layer

/-- The dyadic radius of the outer layer indexed by i, starting at 1. -/
def layerRadius (i : ℕ) : ℝ := (2 : ℝ) ^ i

/-- A uniform bound on the number of layers relative to 1 + log L. -/
def layerCountFactor : ℝ := 1 + (Real.log 2)⁻¹

/-- Geometric sum of the outer weights. -/
def radialMass (q : ℝ) : ℝ := (1 - (2 : ℝ) ^ (1 - q))⁻¹

/-- Scale-independent constant for the four combined error terms. -/
def estimateConstant (B q : ℝ) : ℝ :=
  4 * B ^ 2 + B + 2 * B ^ 2 * (layerCountFactor + 1 + (B + radialMass q))

theorem layerCountFactor_pos : 0 < layerCountFactor :=
  add_pos zero_lt_one (inv_pos.mpr (Real.log_pos (by norm_num)))

theorem radialMass_pos {q : ℝ} (hq : 1 < q) : 0 < radialMass q :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num : (1 : ℝ) < 2) (sub_neg.mpr hq)))

theorem estimateConstant_nonneg {B q : ℝ} (hB : 1 ≤ B) (hq : 1 < q) :
    0 ≤ estimateConstant B q := by
  have := layerCountFactor_pos
  have := radialMass_pos hq
  unfold estimateConstant
  positivity

namespace Scale

/-- Ordinary cells use the mirror exponent 1 and exceptional cells use 0.
The local test is supplied separately for core and outer layers. -/
def ControlledLayer (s : Scale) (B d : ℝ) (test : ℝ → Cell → Prop) (A : Layer) : Prop :=
  (A.ordinary.size : ℝ) ≤ B * s.N ^ 3 ∧
  (A.exceptional.size : ℝ) ≤ B * s.M * s.N ^ 2 ∧
  (∀ i, s.ControlledReplacement B d (A.ordinary.cell i) ∧ test 1 (A.ordinary.cell i)) ∧
  (∀ i, s.ControlledReplacement B d (A.exceptional.cell i) ∧ test 0 (A.exceptional.cell i))

/-- The observation quotient, exterior covariance, telescoping error and
individual cell bounds. The additive allowance ε can absorb the microscopic
limit error at fixed observation parameters. -/
structure ControlledTable (s : Scale) (B ε F : ℝ) (T : Table) : Prop where
  dyadic : layerRadius T.k = s.L
  difference : |F - T.covariance / (2 * s.h)| ≤
    4 * B ^ 2 * s.N ^ 8 * s.L ^ 2 * s.h ^ (1 - 2 * s.δ) + ε
  boundary : |T.boundary| ≤ B * s.N ^ 4 * s.L ^ (1 - s.q) * s.h ^ (-s.δ) + ε
  telescope : |T.covariance / (2 * s.h) -
    (T.boundary + (T.core.total + ∑ i, (T.outer i).total))| ≤ ε
  core : s.ControlledLayer B 1 (s.ControlledCore B) T.core
  outer : ∀ i : Fin T.k, s.ControlledLayer B (layerRadius i.val)
    (fun σ => s.ControlledOuter B σ (layerRadius i.val)) (T.outer i)

end Scale
end UniqueCFT.Observation
end
