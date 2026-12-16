module

public import UniqueCFT.Lattice.Transfer.Realization
public import UniqueCFT.Field.MomentDeterminationMesh
import NonzeroQFT.MomentCutoff
import IsingI.Moments

/-!
# Exponential readings of a compact magnetic probe

The second moment on the common sample space is the Laplace transform
of the doubled test. This identity leaves the sign of the test arbitrary.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Filter Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (integrable_probeFieldLaw_of_continuous)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem field_exp_mem (hμ : IsSubsequentialScalingLimit ν p a μ) (f : RealTest)
    (hf : HasCompactSupport ⇑f) :
    MemLp (fun φ : TemperedField => Real.exp (φ f)) 2 μ.toMeasure := by
  have hm := Real.continuous_exp.comp
    (continuous_eval_const f : Continuous (fun ω : TemperedField => ω f))
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hc : HasCompactSupport (⇑((2 : ℝ) • f)) := hf.smul_left (f := fun _ => (2 : ℝ))
  refine (integrable_exp_abs_test hμ hc).mono' (hm.pow 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun φ => by
    simp only [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, map_smul, smul_eq_mul,
      two_mul, sq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (le_abs_self _)

namespace Realization

variable (w : Realization ν p a μ)

theorem field_preserving (n : ℕ) :
    MeasurePreserving (w.field n) (law μ) (normalizedFieldLaw ν p (a n)).toMeasure := by
  have hm : MeasurePreserving (normalizedMagnetization ν p (a n)) ν.val.toMeasure
      (normalizedFieldLaw ν p (a n)).toMeasure := by
    refine ⟨normalized_measurable ν p (w.limit.1.1 n), ?_⟩
    rw [normalizedFieldLaw, ProbabilityMeasure.toMeasure_map]
  exact hm.comp (w.measure n)

theorem exp_mem (f : RealTest) (n : ℕ) :
    MemLp (fun ω => Real.exp (w.field n ω f)) 2 (law μ) := by
  have hm := Real.continuous_exp.comp
    (continuous_eval_const f : Continuous (fun ω : TemperedField => ω f))
  have hi : MemLp (fun φ : TemperedField => Real.exp (φ f)) 2
      (normalizedFieldLaw ν p (a n)).toMeasure := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    exact integrable_probeFieldLaw_of_continuous ν.val (IsingI.asProbe p)
      (w.limit.1.1 n) (hm.pow 2)
  exact hi.comp_measurePreserving (w.field_preserving n)

theorem exp_second (f : RealTest) (hf : HasCompactSupport ⇑f) :
    Tendsto (fun n => ∫ ω, Real.exp (w.field n ω f) ^ 2 ∂law μ)
      atTop (𝓝 (∫ ω, Real.exp (ω.1 f) ^ 2 ∂law μ)) := by
  have hc : HasCompactSupport (⇑((2 : ℝ) • f)) := hf.smul_left (f := fun _ => (2 : ℝ))
  have he {T : Space → TemperedField} {ρ : FieldLaw}
      (hT : MeasurePreserving T (law μ) ρ.toMeasure) :
      (∫ ω, Real.exp (T ω f) ^ 2 ∂law μ) = fieldLaplace ρ ((2 : ℝ) • f) := by
    have hm : Continuous (fun φ : TemperedField => Real.exp (φ ((2 : ℝ) • f))) :=
      Real.continuous_exp.comp (continuous_eval_const _)
    rw [fieldLaplace, ← hT.map_eq, integral_map hT.measurable.aemeasurable
      hm.measurable.aestronglyMeasurable]
    simp only [map_smul, smul_eq_mul, two_mul, Real.exp_add, sq]
  rw [he (limit_law μ)]
  exact (tendsto_fieldLaplace w.limit hc).congr fun n => (he (w.field_preserving n)).symm

end Realization
end UniqueCFT.Transfer

end
