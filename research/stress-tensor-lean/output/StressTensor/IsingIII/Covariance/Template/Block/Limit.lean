module

public import StressTensor.IsingIII.Covariance.Template.Block.Conditional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The finite estimates hold for any fixed number of allowed changes.
Approximation from larger intervals preserves the factor `1 + L` even
when the limiting distribution has atoms at the endpoints. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Block

open QFTModel.Ising3D
open Filter MeasureTheory
open StressTensor.IsingIII.Fluctuation (avg Blocks)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (freeBoxLaw freeBoxMass freeBoxMass_nonneg extendBoxConfig)
open scoped Topology

theorem tendsto_avg (ν : CriticalState) (f : SpinConfiguration → ℝ) (hf : Continuous f) :
    Tendsto (fun r => avg (freeBoxMass (r := r) criticalBeta) (fun σ => f (extendBoxConfig σ)))
      atTop (𝓝 (∫ σ, f σ ∂ν.val.toMeasure)) := by
  have ht : Tendsto (freeBoxLaw criticalBeta) atTop (𝓝 ν.val) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.tendsto_freeBoxLaw ν.property
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)).congr fun r => ?_
  change (∫ σ, f σ ∂Measure.sum (fun τ :
      ConstructiveQFT.Model.Ising3D.ScalingLimit.BoxConfig r =>
    ENNReal.ofReal (freeBoxMass criticalBeta τ) • Measure.dirac (extendBoxConfig τ))) = _
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [ENNReal.toReal_ofReal (freeBoxMass_nonneg criticalBeta r _), smul_eq_mul, avg]

/-- Pass both estimates to the same infinite-volume state. -/
theorem infinite_bounds (ν : CriticalState) (X : SpinConfiguration → ℝ) (hX : Continuous X)
    {I K : Type} [Fintype I] [Fintype K] (hn : 0 < Fintype.card I)
    {B d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hb : ∀ᶠ r : ℕ in atTop, ∃ T : I → K → BoxConfig r → BoxConfig r,
      Blocks (freeBoxMass (r := r) criticalBeta) (fun σ => X (extendBoxConfig σ)) T B d) :
    Fintype.card I * d ^ 2 ≤
      (Fintype.card K * (1 + B)) ^ 2 * (∫ σ, X σ ^ 2 ∂ν.val.toMeasure) ∧
    ∀ b L : ℝ, 0 ≤ L →
      Fintype.card I * d ^ 2 * (ν.val.toMeasure.real {σ | |X σ - b| ≤ L}) ^ 2 ≤
        (Fintype.card K * (1 + B)) ^ 2 * (1 + L) ^ 2 := by
  constructor
  · apply ge_of_tendsto ((tendsto_avg ν (fun σ => X σ ^ 2) (hX.pow 2)).const_mul _)
    filter_upwards [hb] with r hr
    obtain ⟨T, hT⟩ := hr
    exact hT.second hn hd
  intro b L hL
  have ht : Tendsto id (𝓝[>] L) (𝓝 L) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply ge_of_tendsto (((ht.const_add 1).pow 2).const_mul _)
  filter_upwards [self_mem_nhdsWithin] with M hM
  change L < M at hM
  let f (σ : SpinConfiguration) := min 1 (max 0 ((M - |X σ - b|) / (M - L)))
  have hf : Continuous f := continuous_const.min (continuous_const.max
    ((continuous_const.sub (hX.sub continuous_const).abs).div_const _))
  have hf₀ (σ : SpinConfiguration) : 0 ≤ f σ := le_min zero_le_one (le_max_left _ _)
  have hm : MeasurableSet {σ | |X σ - b| ≤ L} :=
    measurableSet_le (hX.sub continuous_const).abs.measurable measurable_const
  have hmeasure : ν.val.toMeasure.real {σ | |X σ - b| ≤ L} ≤
      ∫ σ, f σ ∂ν.val.toMeasure := by
    rw [← integral_indicator_one hm]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hm)
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    intro σ
    by_cases hσ : |X σ - b| ≤ L
    · rw [Set.indicator_of_mem (show σ ∈ {τ | |X τ - b| ≤ L} from hσ)]
      exact le_min le_rfl (le_max_of_le_right
        ((one_le_div (sub_pos.mpr hM)).mpr (sub_le_sub_left hσ _)))
    rw [Set.indicator_of_notMem (show σ ∉ {τ | |X τ - b| ≤ L} from hσ)]
    exact hf₀ σ
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg hmeasure 2)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans ?_
  apply le_of_tendsto (((tendsto_avg ν f hf).pow 2).const_mul _)
  filter_upwards [hb] with r hr
  obtain ⟨T, hT⟩ := hr
  apply hT.interval hn hd hd' b M (hL.trans hM.le) (fun σ => f (extendBoxConfig σ))
    (fun _ => hf₀ _) (fun _ => min_le_left _ _)
  intro σ hσ
  unfold f
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hσ.le)
    (sub_nonneg.mpr hM.le)), min_eq_right zero_le_one]

end StressTensor.IsingIII.Covariance.Template.Block
end
