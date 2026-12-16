module

public import UniqueCFT.Conformal.Domain.Spatial
public import UniqueCFT.Lattice.Even.Sample.Window
public import UniqueCFT.Lattice.TwoPoint.Dimension
public import UniqueCFT.Analysis.HarmonicProfile
import IsingI.Moments

/-! The covariance formula on overlapping compact tests. The sampled
lattice readout limit excludes an additional distribution supported
on the diagonal. This step is needed before the time layer shrinks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Sampling QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {Δ : ℝ} {f g : RealTest}

def kernel (Δ c : ℝ) (x y : Point 2) := radius (y-x) ^ (-2*Δ) * c

theorem covariance (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : HasCompactSupport (g : Point 2 → ℝ)) :
    (∫ z, z f * z g ∂μ.toMeasure) =
      ∫ z : Point 2 × Point 2, f z.1 * g z.2 * kernel Δ (radial K 1) z.1 z.2 := by
  obtain ⟨L,hL,hf'⟩ := within_of_compact hf
  obtain ⟨D,hD,hg'⟩ := within_of_compact hg
  let R := L + D + 1
  have hR : 0 < R := by unfold R; positivity
  let Q n := floorGrid (hμ.1.1 n)
  have ht := tendsto_readout_mul (ν := ν) hμ hK hR Q Q
    (sampledWeights hμ.1 Q f) (sampledWeights hμ.1 Q g)
  have he := ((IsingI.mixed_moments_converge ν p a μ hμ).1 2 ![f,g]).2.2
  have hm : mixedMoment μ ![f,g] = ∫ z, z f * z g ∂μ.toMeasure := by
    simp [mixedMoment,Fin.prod_univ_two]
  rw [hm] at he
  refine (tendsto_nhds_unique_of_eventuallyEq he ht ?_).trans ?_
  · filter_upwards [hμ.1.2.eventually_le_const zero_lt_one] with n hn
    rw [normalized_mixed_eq _ _ (hμ.1.1 n)]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    have hu (x) (hx : f x ≠ 0) : ‖x‖ + a n ≤ R := by
      have hh := le_of_not_gt (mt (hf' x) hx)
      unfold R
      linarith
    have hv (x) (hx : g x ≠ 0) : ‖x‖ + a n ≤ R := by
      have hh := le_of_not_gt (mt (hg' x) hx)
      unfold R
      linarith
    simp [Fin.prod_univ_two, Q, sampledWeights, floor_readout ν p (hμ.1.1 n) hf hu,
      floor_readout ν p (hμ.1.1 n) hg hv]
  · let F := fun z : Point 2 × Point 2 => f z.1 * g z.2 * kernel Δ (radial K 1) z.1 z.2
    refine Eq.trans (b := ∫ z, F z ∂(localVolume R).prod (localVolume R)) ?_ ?_
    · apply integral_congr_ae
      filter_upwards [ae_pair R] with z hz
      rw [limitPair, TwoPoint.pair_power hμ hs hK (sub_ne_zero.mpr hz.1.symm)]
      rfl
    rw [localVolume, Measure.prod_restrict]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have h : f z.1 = 0 ∨ g z.2 = 0 := by
      by_cases hu : L < ‖z.1‖
      · exact .inl (hf' _ hu)
      by_cases hv : D < ‖z.2‖
      · exact .inr (hg' _ hv)
      exfalso
      apply hz
      constructor <;> rw [Metric.mem_closedBall, dist_zero_right] <;> unfold R <;> linarith
    rcases h with h | h <;> simp [F,h]

theorem moment_mem (hμ : IsSubsequentialScalingLimit ν p a μ) (f : RealTest) :
    MemLp (fun z : TemperedField => z f) 2 μ.toMeasure := by
  refine (memLp_two_iff_integrable_sq
    (continuous_eval_const f).measurable.aestronglyMeasurable).mpr ?_
  simpa only [Fin.prod_univ_two, sq] using
    ((IsingI.mixed_moments_converge ν p a μ hμ).1 2 (fun _ => f)).1

def vector (hμ : IsSubsequentialScalingLimit ν p a μ) (f : RealTest) : Lp ℝ 2 μ.toMeasure :=
  (moment_mem hμ f).toLp _

theorem vector_ae (hμ : IsSubsequentialScalingLimit ν p a μ) (f : RealTest) :
    (vector hμ f : TemperedField → ℝ) =ᵐ[μ.toMeasure] fun z => z f :=
  (moment_mem hμ f).coeFn_toLp

theorem vector_inner (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : HasCompactSupport (g : Point 2 → ℝ)) :
    ⟪vector hμ f, vector hμ g⟫_ℝ =
      ∫ z : Point 2 × Point 2, f z.1 * g z.2 * kernel Δ (radial K 1) z.1 z.2 := by
  rw [← covariance hμ hs hK hf hg, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vector_ae hμ f,vector_ae hμ g] with z h₁ h₂
  rw [Real.inner_apply,h₁,h₂,mul_comm]

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
