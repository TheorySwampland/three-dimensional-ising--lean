module

public import UniqueCFT.Conformal.Radial.EvenMean
public import UniqueCFT.Lattice.Signed.Local
import UniqueCFT.Conformal.Radial.Bound
import UniqueCFT.Lattice.Signed.Proof
import UniqueCFT.Lattice.TwoPoint.Power
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The signed local determinant applies to the whole radial space.
Contracting the two interior readings by time `t` costs a strictly higher
exponential rate than two magnetic matrix coefficients. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Signed UniqueCFT.Coupling
open Real (exp exp_pos)
open scoped Topology RealInnerProductSpace

namespace Lowest

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {K : CorrelationKernel}

private theorem local_reading {U : Set (Point 2)} {u : Ambient μ}
    (hu : u ∈ localSpace μ U) : Reading μ.toMeasure (localField U) u :=
  ⟨mem_lpMeas_iff_aestronglyMeasurable.mp hu, (Lp.memLp u).integrable (by norm_num)⟩

private theorem det_cost (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    {R : ℝ} (hR : 0 < R) (C ζ t : ℝ) :
    C * (exp (-t) / R) ^ ζ * (UniqueCFT.radial K R / UniqueCFT.radial K (exp (-t))) =
      C * R ^ (-2 * Δ) / R ^ ζ * exp (-t * (2 * Δ + ζ)) := by
  have he : exp (-t) ^ ζ / exp (-t) ^ (-2 * Δ) = exp (-t * (2 * Δ + ζ)) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_sub]
    congr 1
    ring
  rw [UniqueCFT.TwoPoint.radial_power hμ hs hK hR,
    UniqueCFT.TwoPoint.radial_power hμ hs hK (exp_pos _),
    mul_div_mul_right _ _ (UniqueCFT.TwoPoint.radial_pos hμ hK zero_lt_one).ne',
    Real.div_rpow (exp_pos _).le hR.le, ← he]
  ring

/-- All sphere vectors are eligible. The constants and the large-time
threshold do not depend on any of the four vectors. -/
theorem radial_minor (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    ∃ C ζ : ℝ, 0 < C ∧ 0 < ζ ∧ ∀ᶠ t : ℝ in atTop, ∀ x y u v : Space μ,
      Minor μ.toMeasure (C * exp (-t * (2 * Δ + ζ)))
        (move hs t x.val) (move hs t y.val) u.val v.val := by
  obtain ⟨b, C, ζ, _, hC, hζ, he⟩ :=
    exists_local_determinant ν (UniqueCFT.Mixing.signedDeterminant ν)
  let R : ℝ := 1 / 4
  have hR : 0 < R := by norm_num [R]
  refine ⟨C * R ^ (-2 * Δ) / R ^ ζ, ζ, by positivity, hζ, ?_⟩
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul b
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hR] with t hsep x y u v
  have hi (z : Point 2) (hz : z ∈ inside (exp (-t))) : dist z 0 ≤ exp (-t) := by
    rw [dist_zero_right]
    exact (UniqueCFT.norm_le_euclidean_radius _).trans (show radius _ < exp (-t) from hz).le
  have ho (z : Point 2) (hz : z ∈ outside 1) : R ≤ dist z 0 := by
    have hz₀ : (0 : Point 2) ∈ inside (1/2) := by norm_num [inside, radius]
    rw [dist_comm]
    exact (show R = (1 - 1 / 2) / 2 by norm_num [R]).trans_le (radial_gap hz₀ hz)
  have hin (w : Space μ) : move hs t w.val ∈ localSpace μ (inside (exp (-t))) := by
    simpa only [mul_one] using move_inside hs (below_inside μ w.property) t
  have hd := he hμ hK 0 (exp_pos _) hsep _ _ hi ho
  rw [det_cost hμ hs hK hR] at hd
  exact hd.det (local_reading (hin x)) (local_reading (hin y))
    (local_reading (below_outside μ u.property)) (local_reading (below_outside μ v.property))

end Lowest

end StressTensor.IsingIII.EvenCurrent
end
