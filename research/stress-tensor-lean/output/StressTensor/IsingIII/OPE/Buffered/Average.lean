module

public import StressTensor.Primary.Basic
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp

/-! Bochner averaging of a directional pair estimate. The second moment
removes the trace contribution, and averaging the norm bound costs no
constant for a probability law. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Matrix.Norms.Elementwise

variable {ω : Measure (Point 2)}

/-- Continuity only on the sphere suffices even for atomic angular laws. -/
theorem integrable_on_directions {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure ω]
    {P : Point 2 → E} (hP : ContinuousOn P {f | radius f = 1})
    (hu : ∀ᵐ f ∂ω, radius f = 1) : Integrable P ω := by
  have hr : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
  have hc : IsCompact {f : Point 2 | radius f = 1} := by
    refine (isCompact_closedBall (0 : Point 2) 1).of_isClosed_subset
      (isClosed_eq hr continuous_const) ?_
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (UniqueCFT.norm_le_euclidean_radius f).trans_eq hf
  have hi := hP.integrableOn_compact (μ := ω) hc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (s := {f | radius f = 1}) hu] at hi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Point 2 → E} {T : Tensor →ₗ[ℝ] E} {b c ε : ℝ} {e : Point 2}

/-- Integrate first in the finite-dimensional matrix space, then
apply the continuous linear map into the target Banach space. -/
theorem mean_shear [IsProbabilityMeasure ω] (hT : T 1 = 0) (e : Point 2)
    (hu : ∀ᵐ f ∂ω, radius f = 1)
    (hm : ∀ i j : Fin 3, (∫ f, f i * f j ∂ω) = if i = j then (1 : ℝ) / 3 else 0) :
    Integrable (fun f => T (Primary.shear e f)) ω ∧
      (∫ f, T (Primary.shear e f) ∂ω) = T (Matrix.vecMulVec e e) := by
  have hi := integrable_on_directions (E := Tensor) (P := fun f => Matrix.vecMulVec f f)
    (continuous_id.matrix_vecMulVec continuous_id).continuousOn hu
  have hd : (∫ f, Matrix.vecMulVec f f ∂ω) = ((1 : ℝ) / 3) • (1 : Tensor) := by
    ext i j
    have hh := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.integral_comp_comm hi
    change (∫ f, f i * f j ∂ω) = (∫ f, Matrix.vecMulVec f f ∂ω) i j at hh
    rw [← hh, hm, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp
  have hI := (integrable_const (μ := ω) (Matrix.vecMulVec e e)).sub' hi
  refine ⟨T.toContinuousLinearMap.integrable_comp hI, ?_⟩
  apply (T.toContinuousLinearMap.integral_comp_comm hI).trans
  change T (∫ f, Matrix.vecMulVec e e - Matrix.vecMulVec f f ∂ω) = _
  rw [integral_sub (integrable_const _) hi, hd, map_sub, map_smul, hT]
  simp

/-- A uniform bound for two directions passes unchanged to the
difference from the angular average, in the norm of the target space. -/
theorem angular_of_pair (hP : ContinuousOn P {f | radius f = 1}) (hT : T 1 = 0)
    (hpair : ∀ f : Point 2, radius f = 1 →
      ‖b • (P e - P f) - c • T (Primary.shear e f)‖ ≤ ε)
    (ω : Measure (Point 2)) (hω : IsProbabilityMeasure ω)
    (hu : ∀ᵐ f ∂ω, radius f = 1)
    (hm : ∀ i j : Fin 3, (∫ f, f i * f j ∂ω) = if i = j then (1 : ℝ) / 3 else 0) :
    Integrable P ω ∧
      ‖b • (P e - ∫ f, P f ∂ω) - c • T (Matrix.vecMulVec e e)‖ ≤ ε := by
  have hi := integrable_on_directions hP hu
  obtain ⟨ht,he⟩ := mean_shear hT e hu hm
  have hb : Integrable (fun f => b • (P e - P f)) ω :=
    ((integrable_const (P e)).sub' hi).smul b
  have hc : Integrable (fun f => c • T (Primary.shear e f)) ω := ht.smul c
  have h := norm_integral_le_of_norm_le_const
    (f := fun f => b • (P e - P f) - c • T (Primary.shear e f)) (hu.mono hpair)
  rw [integral_sub hb hc, integral_smul, integral_sub (integrable_const _) hi,
    integral_smul, he] at h
  exact ⟨hi, by simpa using h⟩

end StressTensor.IsingIII.OPE.Buffered
