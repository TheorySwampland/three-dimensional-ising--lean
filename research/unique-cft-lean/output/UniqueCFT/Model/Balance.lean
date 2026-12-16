module

public import UniqueCFT.Model.StripAverage
public import UniqueCFT.Model.Equality
public import UniqueCFT.Lattice.Loop.Balance

/-!
# Selection before rigidity

A single sequence of physical radii supplies a magnetic tangent and the
two limiting entropy readings in the required order. The choice does
not use any bound on continuum mutual information. Fixedness is isolated
from this unconditional selection step.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set Selection Selection.Loop Entropy.Sweep Real
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x : ℝ} {i : FieldLaw → ℝ → ℝ}

/-- All observations are along the same real radii. The inequality is
the direction obtained by selecting times on the original lattice. -/
structure BalancedTangent (ν : CriticalState) (p : NormalizationTest) (α : ℝ)
    (t : ℕ → ℝ) (μ : FieldLaw) (y x : ℝ) : Prop where
  late : Tendsto t atTop atTop
  field : IsSubsequentialScalingLimit ν p (fun j => exp (-(t j))) μ
  straight : Tendsto (smooth α (straightLog (planeEntropy ν)) ∘ t) atTop (𝓝 y)
  strip : Tendsto (smooth α (pairLog (planeEntropy ν)) ∘ t) atTop (𝓝 x)
  nonnegative : 0 ≤ y
  order : y ≤ x

theorem exists_balanced_tangent (ν : CriticalState) (p : NormalizationTest) (hα : 0 < α) :
    ∃ (t : ℕ → ℝ) (μ : FieldLaw) (y x : ℝ), BalancedTangent ν p α t μ y x := by
  obtain ⟨u, y, x, ht, hy, hx, hn, hl⟩ := plane_balanced_sequence ν hα
  obtain ⟨k, z, hk, hz⟩ := magneticOrbit_compactTail ν p u ht
  have hlate := ht.comp hk.tendsto_atTop
  obtain ⟨μ, hμ, _⟩ := exists_law_of_magneticOrbit_tendsto hlate hz
  exact ⟨u ∘ k, μ, y, x, hlate, hμ, hy.comp hk.tendsto_atTop,
    hx.comp hk.tendsto_atTop, hn, hl⟩

theorem BalancedTangent.profile (h : BalancedTangent ν p α t μ y x) :
    Tendsto (magneticOrbit ν p ∘ t) atTop (𝓝 (lawProfile μ)) :=
  (isSubsequentialScalingLimit_iff_magneticOrbit h.late).mp h.field

theorem BalancedTangent.quantum (h : BalancedTangent ν p α t μ y x) :
    IsSubsequentialQFTLimit ν μ ∧ ∃ R : WightmanFamily 2, IsNonGaussianQuantumField μ R :=
  tangent_quantum_field h.field

theorem BalancedTangent.identify_strip (h : BalancedTangent ν p α t μ y x)
    (hi : HasStripReading ν p i) (hα : 0 < α) : x = stripAverage i α μ :=
  tendsto_nhds_unique h.strip (hi.average hα h.late h.profile)

/-- The continuum lower comparison, when available, must be sharp. -/
theorem BalancedTangent.saturates (h : BalancedTangent ν p α t μ y x)
    (hi : HasStripReading ν p i) (hα : 0 < α) {g : ℝ}
    (hl : stripAverage i α μ ≤ g) (hu : g ≤ y) :
    y = x ∧ g = stripAverage i α μ := by
  have he := h.identify_strip hi hα
  exact ⟨le_antisymm h.order (he.le.trans (hl.trans hu)),
    le_antisymm (hu.trans (h.order.trans he.le)) hl⟩

/-- To produce one scale-covariant non-Gaussian quantum field it suffices
to rule out failure of the two scale tests on a balanced tangent. -/
theorem scale_tangent_of_balance (hα : 0 < α)
    (hf : ∀ (t : ℕ → ℝ) (μ : FieldLaw) (y x : ℝ), BalancedTangent ν p α t μ y x →
      transportLaw p μ 2 (by norm_num) = μ ∧ transportLaw p μ 3 (by norm_num) = μ) :
    ∃ (μ : FieldLaw) (Δ : ℝ) (R : WightmanFamily 2), IsSubsequentialQFTLimit ν μ ∧
      IsNonGaussianQuantumField μ R ∧ IsScaleCovariant μ Δ ∧ 1/2 < Δ ∧ Δ < 3/4 := by
  obtain ⟨t, μ, y, x, h⟩ := exists_balanced_tangent ν p hα
  obtain ⟨hq, R, hR⟩ := h.quantum
  have hu := (fixed_iff_two_three (ν := ν) h.field).mpr (hf t μ y x h)
  obtain ⟨Δ, hs⟩ := (fixed_iff_scale_covariant (ν := ν) h.field).mp hu
  obtain ⟨K, hK⟩ := exists_kernel (ν := ν) h.field
  exact ⟨μ, Δ, R, hq, hR, hs, TwoPoint.strict_dimension_bounds h.field hs hK⟩

end UniqueCFT
end
