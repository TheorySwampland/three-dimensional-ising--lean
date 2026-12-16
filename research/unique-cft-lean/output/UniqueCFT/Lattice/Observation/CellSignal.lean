module

public import UniqueCFT.Observation.CellEnergy
public import UniqueCFT.Observation.CellFluctuation
public import UniqueCFT.Lattice.Even.ReadoutLimit
public import UniqueCFT.Lattice.TwoPoint.Power
import UniqueCFT.Analysis.HarmonicProfile

/-! Signal energy in a truncated core test. The asymptotic two-point
function may be used after the finite-grid sampling limit. Neither a
uniform pointwise power law on the microscopic mesh nor regularity of the
boundary of the truncation is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {Δ u R B : ℝ} {c : Point 2} {f : Point 2 → ℝ}

theorem integrable_ballEnergy (hΔ : Δ < 3 / 2) (c : Point 2) (u : ℝ) :
    Integrable (ballEnergy Δ c u) ((volume : Measure (Point 2)).prod volume) := by
  have hi := integrable_difference_rpow (α := 2 * Δ) (by linarith) (u + ‖c‖)
  simp only [localVolume, Measure.prod_restrict, neg_mul_eq_neg_mul] at hi
  have hc : Metric.closedBall c u ⊆ Metric.closedBall (0 : Point 2) (u + ‖c‖) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := Metric.mem_closedBall.mp hx
    rw [dist_eq_norm] at h
    exact (norm_le_norm_sub_add x c).trans (add_le_add_left h _)
  unfold ballEnergy
  apply (integrable_indicator_iff measurableSet_closedBall).mpr
  apply hi.mono_measure
  apply Measure.restrict_mono _ le_rfl
  rw [← closedBall_prod_same]
  exact Set.prod_mono hc hc

/-- The coefficient is independent of the radius, the location of the
cell and the observation window. -/
def signalCost (K : CorrelationKernel) (Δ B : ℝ) : ℝ :=
  Real.sqrt (B ^ 2 * |radial K 1| * ∫ z, ballEnergy Δ 0 1 z ∂(volume : Measure (Point 2)).prod volume)

/-- A weight supported in any translated ball is allowed to change sign. -/
theorem limitPair_ball_le (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hlo : 0 ≤ Δ) (hhi : Δ < 3 / 2) (hu : 0 < u)
    (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, f x ≠ 0 → x ∈ Metric.closedBall c u) (R : ℝ) :
    (∫ z, f z.1 * f z.2 * limitPair K z.1 z.2 ∂(localVolume R).prod (localVolume R)) ≤
      (signalCost K Δ B * u ^ (3 - Δ)) ^ 2 := by
  let A := B ^ 2 * |radial K 1|
  have ha : 0 ≤ A := by unfold A; positivity
  have hi := (integrable_ballEnergy hhi c u).const_mul A
  have hdom : (localVolume R).prod (localVolume R) ≤
      (volume : Measure (Point 2)).prod volume := by
    rw [localVolume, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hn : 0 ≤ᵐ[(volume : Measure (Point 2)).prod volume]
      (fun z => A * ballEnergy Δ c u z) :=
    .of_forall fun z => mul_nonneg ha (ballEnergy_nonneg _ _ _ _)
  apply le_trans (le_abs_self _)
  apply abs_integral_le_integral_abs.trans
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hi.mono_measure hdom) ?_) ((integral_mono_measure hdom hn hi).trans_eq ?_)
  · filter_upwards [ae_pair R] with z hz
    have hpos := mul_nonneg ha (ballEnergy_nonneg Δ c u z)
    by_cases h1 : f z.1 = 0
    · simpa only [h1, zero_mul, abs_zero] using hpos
    by_cases h2 : f z.2 = 0
    · simpa only [h2, mul_zero, zero_mul, abs_zero] using hpos
    have hz' : z ∈ Metric.closedBall (c, c) u := by
      rw [← closedBall_prod_same]
      exact ⟨hc _ h1, hc _ h2⟩
    have hs' := sub_ne_zero.mpr hz.1.symm
    have hpow := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hs')
      (norm_le_euclidean_radius _) (show -2 * Δ ≤ 0 by linarith)
    have hn' : 0 ≤ radius (z.2 - z.1) := Real.sqrt_nonneg _
    dsimp only [A, ballEnergy, limitPair]
    rw [Set.indicator_of_mem hz', TwoPoint.pair_power hμ hs hK hs', abs_mul, abs_mul,
      abs_mul, abs_of_nonneg (Real.rpow_nonneg hn' _), mul_right_comm (_ ^ 2), sq B]
    have hb' := (abs_nonneg _).trans (hb z.1)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (hb _) (hb _) (abs_nonneg _) hb') hpow
        (Real.rpow_nonneg hn' _) (by positivity)) (abs_nonneg _)
  · have hnn : 0 ≤ ∫ z, ballEnergy Δ 0 1 z ∂(volume : Measure (Point 2)).prod volume :=
      integral_nonneg fun _ => ballEnergy_nonneg _ _ _ _
    rw [integral_const_mul, integral_ballEnergy Δ c hu, signalCost, mul_pow,
      Real.sq_sqrt (by positivity)]
    unfold A
    ring

end UniqueCFT.Observation
end
