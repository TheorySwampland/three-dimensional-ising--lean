module

public import StressTensor.Experiment.Perturb.Moment
public import UniqueCFT.Observation.Entropy.Sum
import NonzeroQFT.Magnetization
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Ring

/-! Strong magnetic convergence for translations of a fixed finite
family, on the original spin probability space at each lattice mesh.
The fourth moment of a pair is one instance of the general 2m moment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Perturb

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (L2Bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open StressTensor.Unit (magnetic)
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {m : ℕ} {f : Fin m → RealTest} {d e : ℝ → Point 2} {a : ℝ}

theorem magnetic_memLp (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (f : Fin m → RealTest) (ha : 0 < a) : MemLp (magnetic z f a⁻¹) 2 ν.val.toMeasure := by
  have hc : Continuous (magnetic z f a⁻¹) := by
    change Continuous (fun σ => magnetic z f a⁻¹ σ)
    simp only [magnetic, inv_inv]
    exact continuous_finsetProd _ fun i _ =>
      continuous_const.mul ((continuous_eval_const _).comp (continuous_rawMagnetization ha))
  exact hc.memLp_of_hasCompactSupport (.of_compactSpace _)

theorem magnetic_pair (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (f g : Fin m → RealTest) (ha : IsMagnetizationAtMesh a) :
    (∫ σ, magnetic z f a⁻¹ σ * magnetic z g a⁻¹ σ ∂ν.val.toMeasure) =
      mixedMoment (rescaledFieldLaw ν a (z a)) (Fin.append f g) := by
  have hm : Continuous (fun ω : TemperedField => ∏ i, ω (Fin.append f g i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const _
  rw [mixedMoment, rescaledFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (ha.measurable_smul _).aemeasurable hm.measurable.aestronglyMeasurable]
  simp only [magnetic, inv_inv, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    smul_apply, smul_eq_mul]

theorem shifted_pair (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f) (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a => ∫ σ, magnetic z (fun i => shift (d a) (f i)) a⁻¹ σ *
      magnetic z (fun i => shift (e a) (f i)) a⁻¹ σ ∂ν.val.toMeasure)
      (𝓝[>] 0) (𝓝 (mixedMoment μ (Fin.append f f))) := by
  let v (a : ℝ) := Fin.append (fun _ : Fin m => d a) (fun _ : Fin m => e a)
  have hv (i) : Tendsto (fun a => v a i) (𝓝[>] 0) (𝓝 0) := by
    cases i using Fin.addCases with
    | left i => simpa only [v, Fin.append_left] using hd
    | right i => simpa only [v, Fin.append_right] using he
  have hc : IsCompactFamily (Fin.append f f) := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hf i
    | right i => simpa only [Fin.append_right] using hf i
  refine (shifted_moment hl hc hv).congr' ?_
  filter_upwards [hl.1.1] with a ha
  change IsMagnetizationAtMesh a at ha
  rw [magnetic_pair ν z _ _ ha]
  apply congrArg (mixedMoment _)
  funext i
  cases i using Fin.addCases <;> simp only [v, Fin.append_left, Fin.append_right]

theorem shifted_square (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f) (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a => ∫ σ, (magnetic z (fun i => shift (d a) (f i)) a⁻¹ σ -
      magnetic z f a⁻¹ σ) ^ 2 ∂ν.val.toMeasure) (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun _ : ℝ => (0 : Point 2)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  have he := ((shifted_pair hl hf hd hd).sub
    ((shifted_pair hl hf hd hz).const_mul 2)).add (shifted_pair hl hf hz hz)
  have h0 (g : RealTest) : shift 0 g = g := by ext x; simp
  simp only [h0] at he
  rw [show ∀ b : ℝ, b - 2 * b + b = 0 by intro b; ring] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hu := magnetic_memLp ν z (fun i => shift (d a) (f i)) ha
  have hv := magnetic_memLp ν z f ha
  let u := magnetic z (fun i => shift (d a) (f i)) a⁻¹
  let v := magnetic z f a⁻¹
  have huu : Integrable (fun σ => u σ * u σ) ν.val.toMeasure := hu.integrable_mul hu
  have huv : Integrable (fun σ => 2 * (u σ * v σ)) ν.val.toMeasure :=
    (hu.integrable_mul hv).const_mul 2
  have hvv : Integrable (fun σ => v σ * v σ) ν.val.toMeasure := hv.integrable_mul hv
  have hsub : Integrable (fun σ => u σ * u σ - 2 * (u σ * v σ)) ν.val.toMeasure :=
    huu.sub huv
  rw [← integral_const_mul, ← integral_sub huu huv, ← integral_add hsub hvv]
  apply integral_congr_ae
  filter_upwards with σ
  ring

def error (ν : CriticalState) (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (d : Point 2) (a : ℝ) : ℝ :=
  Real.sqrt (∫ σ, (magnetic z (fun i => shift d (f i)) a⁻¹ σ -
      magnetic z f a⁻¹ σ) ^ 2 ∂ν.val.toMeasure)

theorem error_tendsto (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f) (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a => error ν z f (d a) a) (𝓝[>] 0) (𝓝 0) := by
  simpa only [error, Real.sqrt_zero] using (shifted_square hl hf hd).sqrt

theorem error_bound (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (f : Fin m → RealTest) (d : Point 2) (ha : 0 < a) :
    L2Bound ν.val.toMeasure (fun σ => magnetic z (fun i => shift d (f i)) a⁻¹ σ -
      magnetic z f a⁻¹ σ) (error ν z f d a) := by
  apply L2Bound.of_integral_le ((magnetic_memLp ν z _ ha).sub (magnetic_memLp ν z f ha))
    (Real.sqrt_nonneg _)
  exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge

end StressTensor.Experiment.Perturb
end
