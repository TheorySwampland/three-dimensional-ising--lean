module

public import UniqueCFT.Conformal.Deformation.PathCost
public import UniqueCFT.Conformal.ObservationBoundRangeScale
public import UniqueCFT.Lattice.Collision.LocalParameter
public import UniqueCFT.Lattice.Overlap.Profile

/-! A single choice of observation constants for an entire family of
deformation paths. The magnetic units depend on the prescribed field,
and need not be normalized to a unit two-point coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Overlap Probe

/-- Bound for the local magnetic weights after changing units. -/
def pathWeight (K : CorrelationKernel) : ℝ := max 8 (8 * Real.sqrt (2 * radial K 1))

/-- Upper site dose in local susceptibility units. -/
def pathDose (K : CorrelationKernel) : ℝ := profileCost 2 (8 * Real.sqrt (2 * radial K 1))

theorem pathWeight_ge (K : CorrelationKernel) : 8 ≤ pathWeight K := le_max_left _ _

theorem pathWeight_pos (K : CorrelationKernel) : 0 < pathWeight K :=
  lt_of_lt_of_le (by norm_num) (pathWeight_ge K)

variable {ν : CriticalState} {K : CorrelationKernel} {δ : ℝ}
    {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem pathDose_pos (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) : 0 < pathDose K := by
  have hr := TwoPoint.radial_pos (ν := ν) hμ hK zero_lt_one
  unfold pathDose profileCost
  positivity

/-- Choose the collision parameters first, and refine only after the
amplification order has been fixed. Neither choice uses a test function
or an aligned grid. -/
structure PathParameter (ν : CriticalState) (K : CorrelationKernel) (δ : ℝ) where
  collision : Lattice.Collision.Parameter.{0} ν 32 (pathDose K) 18
  windows : LocalWindows.{0} ν collision.γ (pathDose K) collision.W collision.c collision.K
    collision.δ
  k : ℕ
  large : 128 ≤ k
  positive : 0 < 1 / (k : ℝ)
  size : 1 / (k : ℝ) ≤ collision.δ
  small : Mixture.amplification (4 / δ) ^ 2 *
      (pathWeight K ^ 2 * kernelRatio (collision.geometry positive size).s
        8 collision.derivativeConstant) ≤ 1 / 2

theorem pathParameter_exists (ν : CriticalState) (K : CorrelationKernel) (δ : ℝ) :
    Nonempty (PathParameter ν K δ) := by
  obtain ⟨p, hp⟩ := Lattice.Collision.local_parameter_exists.{0} ν
    (le_refl (32 : ℝ)) (pathDose K) 18
  obtain ⟨k, hk, hl, hδ, hs⟩ := ((eventually_ge_atTop 128).and
    (p.eventually_small_refinement (pathWeight K) 8 (4/δ))).exists
  exact ⟨⟨p, hp, k, hk, hl, hδ, hs⟩⟩

namespace PathParameter

variable (q : PathParameter ν K δ)

theorem eight : 8 ≤ q.k := le_trans (by decide) q.large

theorem k_pos : 0 < q.k := lt_of_lt_of_le (by decide) q.eight

abbrev regime := (q.collision.geometry q.positive q.size).s

abbrev cost := patchLogCostWith δ (pathWeight K) q.k q.regime q.collision.derivativeConstant

theorem cost_nonneg (hδ : δ < 1) : 0 ≤ q.cost :=
  patchLogCostWith_nonneg hδ (pathWeight_pos K).le _ _ _

theorem threshold_pos : 0 < refinementThreshold q.k := refinementThreshold_pos q.k_pos

theorem count_pos : 0 < refinementCount q.k := refinementCount_pos q.k_pos

end PathParameter
end UniqueCFT.Observation.Deformation
end
