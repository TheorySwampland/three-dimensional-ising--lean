module

public import StressTensor.IsingIII.Fluctuation.Interval
public import QFTModel.Ising3D.Definition
public import NonzeroQFT.FreeState
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith

/-! Passing finite conditional block bounds to the infinite critical state.
A continuous majorant gives a closed interval estimate even when one of its
endpoints carries an atom. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open Filter MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (freeBoxLaw freeBoxMass freeBoxMass_nonneg extendBoxConfig)
open scoped Topology

private theorem integral_eq_avg (r : ℕ) (f : SpinConfiguration → ℝ) :
    (∫ σ, f σ ∂(freeBoxLaw criticalBeta r).toMeasure) =
      avg (freeBoxMass (r := r) criticalBeta) (fun σ => f (extendBoxConfig σ)) := by
  change (∫ σ, f σ ∂Measure.sum (fun τ :
      ConstructiveQFT.Model.Ising3D.ScalingLimit.BoxConfig r =>
    ENNReal.ofReal (freeBoxMass criticalBeta τ) • Measure.dirac (extendBoxConfig τ))) = _
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [ENNReal.toReal_ofReal (freeBoxMass_nonneg criticalBeta r _), smul_eq_mul, avg]

private theorem tendsto_avg (ν : CriticalState) (f : SpinConfiguration → ℝ)
    (hf : Continuous f) :
    Tendsto (fun r => avg (freeBoxMass (r := r) criticalBeta) (fun σ => f (extendBoxConfig σ)))
      atTop (𝓝 (∫ σ, f σ ∂ν.val.toMeasure)) := by
  have ht : Tendsto (freeBoxLaw criticalBeta) atTop (𝓝 ν.val) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.tendsto_freeBoxLaw ν.property
  simp only [← integral_eq_avg]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

/-- A closed interval and the square moment are controlled by the same
family of finite blocks, uniformly over the center and radius. -/
theorem infinite_bounds (ν : CriticalState) (X : SpinConfiguration → ℝ) (hX : Continuous X)
    (s : Finset Site) (hn : 0 < s.card) {R d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hb : ∀ᶠ r : ℕ in atTop, ∃ T : ↥s → Fin 3 → BoxConfig r → BoxConfig r,
      Blocks (freeBoxMass (r := r) criticalBeta) (fun σ => X (extendBoxConfig σ)) T R d) :
    (s.card : ℝ) * d ^ 2 ≤ (3 * (1 + R)) ^ 2 * (∫ σ, (X σ) ^ 2 ∂ν.val.toMeasure) ∧
    ∀ b L : ℝ, 0 ≤ L →
      (s.card : ℝ) * d ^ 2 * (ν.val.toMeasure.real {σ | |X σ - b| ≤ L}) ^ 2 ≤
        (3 * (1 + R)) ^ 2 * (2 + L) ^ 2 := by
  have hn' : 0 < Fintype.card ↥s := by rwa [Fintype.card_coe]
  constructor
  · apply ge_of_tendsto ((tendsto_avg ν (fun σ => X σ ^ 2) (hX.pow 2)).const_mul _)
    filter_upwards [hb] with r hr
    obtain ⟨T, hT⟩ := hr
    simpa only [Fintype.card_coe, Fintype.card_fin, Nat.cast_ofNat] using hT.second hn' hd
  intro b L hL
  let f (σ : SpinConfiguration) := min 1 (max 0 (1 + L - |X σ - b|))
  have hf : Continuous f :=
    continuous_const.min (continuous_const.max
      (continuous_const.sub (hX.sub continuous_const).abs))
  have hf₀ (σ : SpinConfiguration) : 0 ≤ f σ :=
    le_min zero_le_one (le_max_left _ _)
  have hmeasure : ν.val.toMeasure.real {σ | |X σ - b| ≤ L} ≤
      ∫ σ, f σ ∂ν.val.toMeasure := by
    have hm : MeasurableSet {σ | |X σ - b| ≤ L} :=
      measurableSet_le (hX.sub continuous_const).abs.measurable measurable_const
    rw [← integral_indicator_one hm]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hm)
      (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    intro σ
    by_cases hσ : |X σ - b| ≤ L
    · rw [Set.indicator_of_mem (show σ ∈ {τ | |X τ - b| ≤ L} from hσ)]
      exact le_min le_rfl (le_max_of_le_right (by change 1 ≤ 1 + L - |X σ - b|; linarith))
    rw [Set.indicator_of_notMem (show σ ∉ {τ | |X τ - b| ≤ L} from hσ)]
    exact hf₀ σ
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg hmeasure 2)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans ?_
  apply le_of_tendsto (((tendsto_avg ν f hf).pow 2).const_mul _)
  filter_upwards [hb] with r hr
  obtain ⟨T, hT⟩ := hr
  have hs (σ : SpinConfiguration) (hσ : 1 + L < |X σ - b|) : f σ = 0 := by
    unfold f
    rw [max_eq_left (sub_nonpos.mpr hσ.le), min_eq_right zero_le_one]
  have he : 1 + (1 + L) = 2 + L := by linarith
  simpa only [Fintype.card_coe, Fintype.card_fin, Nat.cast_ofNat, he] using
    hT.interval hn' hd hd' b (1 + L) (add_nonneg zero_le_one hL)
      (fun σ => f (extendBoxConfig σ)) (fun _ => hf₀ _) (fun _ => min_le_left _ _)
      (fun _ => hs _)

end StressTensor.IsingIII.Fluctuation
end
