module

public import UniqueCFT.Lattice.Even.ReadoutLimit
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionSupport

/-! Cell integration on the floor grid recovers the full lattice field.
Comparison with that grid then gives the mean-square error of any other
sampler, with the same spin law and the same variance unit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rawMagnetization_apply_eq_tsum exists_box_of_hasCompactSupport)
open scoped Topology

variable {a r R : ℝ} {f : RealTest}

/-- Lebesgue integral of a finitely supported function on the floor cells. -/
theorem integral_floorGrid (ha : 0 < a) (u : Site → ℝ) (S : Finset Site)
    (hS : ∀ z ∉ S, u z = 0) :
    (∫ x, u ((floorGrid ha).site x)) = ∑ z ∈ S, a ^ 3 * u z := by
  let A (z : Site) := {x | (floorGrid ha).site x = z}
  have hm (z : Site) : MeasurableSet (A z) :=
    (floorGrid ha).measurable (measurableSet_singleton z)
  have hv (z : Site) : volume (A z) = ENNReal.ofReal a ^ 3 := volume_floorGrid_fiber ha z
  have he (x : Point 2) : u ((floorGrid ha).site x) =
      ∑ z ∈ S, (A z).indicator (fun _ => u z) x := by
    rw [Finset.sum_eq_single ((floorGrid ha).site x)]
    · rw [Set.indicator_of_mem (show x ∈ A ((floorGrid ha).site x) from rfl)]
    · intro z _ hz
      exact Set.indicator_of_notMem (show x ∉ A z from Ne.symm hz) _
    · intro hx
      rw [hS _ hx]
      simp
  have hi (z : Site) : Integrable ((A z).indicator (fun _ => u z)) volume :=
    (integrableOn_const (by rw [hv]; finiteness)).integrable_indicator (hm z)
  simp_rw [he]
  rw [integral_finsetSum S (fun z _ => hi z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_indicator_const _ (hm z), Measure.real, hv, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha.le, smul_eq_mul]

/-- A compactly supported continuum test needs no truncation beyond its
support. -/
theorem readout_eq_integral (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (σ : SpinConfiguration) :
    readout ν p P R f σ =
      (normalization ν p a)⁻¹ * ∫ x, f x * spinValue σ (P.site x) := by
  unfold readout localVolume
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hx' : f x = 0 := by
    by_contra h
    exact hx (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hR x h))
  rw [hx', zero_mul]

/-- The original normalized magnetization is precisely the floor sampler
using the test at the lower corner of each cell. -/
theorem floor_readout (ν : CriticalState) (p : NormalizationTest) (ha : 0 < a)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hR : ∀ x, f x ≠ 0 → ‖x‖ + a ≤ R)
    (σ : SpinConfiguration) :
    readout ν p (floorGrid ha) R (fun x => f (latticePoint a ((floorGrid ha).site x))) σ =
      normalizedMagnetization ν p a σ f := by
  let u := fun z => f (latticePoint a z) * spinValue σ z
  obtain ⟨k, hk⟩ := exists_box_of_hasCompactSupport ha hf
  change ∀ z ∉ box k, f (latticePoint a z) = 0 at hk
  have hraw : rawMagnetization a σ f =
      ∑' z, a ^ 3 * spinValue σ z * f (latticePoint a z) :=
    rawMagnetization_apply_eq_tsum ha σ f
  change (normalization ν p a)⁻¹ * (∫ x in Metric.closedBall (0 : Point 2) R,
    u ((floorGrid ha).site x)) = (normalization ν p a)⁻¹ * rawMagnetization a σ f
  congr 1
  have hu (z) (hz : z ∉ box k) : u z = 0 := by simp only [u, hk z hz, zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_floorGrid ha u (box k) hu, hraw,
    tsum_eq_sum (s := box k) (fun z hz => by rw [hk z hz, mul_zero])]
  · exact Finset.sum_congr rfl fun _ _ => by unfold u; ring
  · intro x hx
    have hzero : f (latticePoint a ((floorGrid ha).site x)) = 0 := by
      by_contra hn
      apply hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdist := (floorGrid ha).close x
      exact (norm_le_norm_sub_add x (latticePoint a ((floorGrid ha).site x))).trans (by
        rw [norm_sub_rev]
        linarith only [hdist, hR _ hn])
    exact mul_eq_zero_of_left hzero _

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- A coupled approximation in the critical spin probability space.
The same conclusion holds for any sequence of admissible samplers. -/
theorem tendsto_readout_sq_error (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (P : ∀ n, Grid (mesh n)) (hR : 0 < R)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    Tendsto (fun n => ∫ σ, (readout ν p (P n) R f σ -
      normalizedMagnetization ν p (mesh n) σ f) ^ 2 ∂ν.val.toMeasure) atTop (𝓝 0) := by
  let Q (n : ℕ) := floorGrid (hμ.1.1 n)
  have ht := tendsto_readout_difference_sq (ν := ν) hμ hK (show 0 < R + 1 by positivity)
    P Q (exactWeights f) (sampledWeights hμ.1 Q f)
  refine ht.congr' ?_
  filter_upwards [hμ.1.2.eventually_le_const zero_lt_one] with n hn
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have hs' (x) (hx : f x ≠ 0) : ‖x‖ ≤ R + 1 := by linarith only [hs x hx]
  have hs'' (x) (hx : f x ≠ 0) : ‖x‖ + mesh n ≤ R + 1 := add_le_add (hs x hx) hn
  dsimp only [exactWeights, sampledWeights, Q]
  rw [floor_readout ν p (hμ.1.1 n) hf hs'', readout_eq_integral ν p (P n) hs',
    readout_eq_integral ν p (P n) hs]

end UniqueCFT.Sampling
end
