module

public import StressTensor.Native.Fourier.Tilt

/-! Sine and cosine form a total family in each local real L² space.
The field law is arbitrary and the compact tests may lie in any region. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}

open UniqueCFT.Entropy.Transfer (boundedSample boundedSample_ae)
open Submodule KernelScale

/-- False selects cosine and true selects sine. -/
def wave (b : Bool) (t : ℝ) : ℝ := if b then Real.sin t else Real.cos t

theorem wave_continuous (b : Bool) : Continuous (wave b) := by
  cases b
  · exact Real.continuous_cos
  · exact Real.continuous_sin

theorem wave_bound (b : Bool) (t : ℝ) : |wave b t| ≤ 1 := by
  cases b
  · exact Real.abs_cos_le_one t
  · exact Real.abs_sin_le_one t

def observable (b : Bool) (f : RealTest) : BoundedContinuousFunction TemperedField ℝ :=
  boundedCylinder (fun _ : Fin 1 => f)
    ((wave_continuous b).comp (continuous_apply (0 : Fin 1)))
    (fun v => wave_bound b (v 0))

theorem observable_apply (b : Bool) (f : RealTest) (ω : TemperedField) :
    observable b f ω = wave b (ω f) := rfl

def probe (μ : FieldLaw) (b : Bool) (f : Cylinder.Test V) : ↥(space μ V) :=
  ⟨boundedSample μ.toMeasure measurable_id (observable b f.val), by
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    have hm : Measurable[localField V] (fun ω : TemperedField => wave b (ω f.val)) :=
      (wave_continuous b).measurable.comp (measurable_eval f.property.1 f.property.2)
    exact ⟨_,hm.stronglyMeasurable,boundedSample_ae measurable_id (observable b f.val)⟩⟩

theorem probe_ae (μ : FieldLaw) (b : Bool) (f : Cylinder.Test V) :
    (probe μ b f).val =ᵐ[μ.toMeasure] fun ω => wave b (ω f.val) :=
  boundedSample_ae measurable_id (observable b f.val)

theorem probe_pair (w : Ambient μ) (b : Bool) (f : Cylinder.Test V) :
    ⟪(probe μ b f).val,w⟫ = ∫ ω, w ω * wave b (ω f.val) ∂μ.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [probe_ae μ b f] with ω hω
  rw [Real.inner_apply,hω,mul_comm]

theorem eq_zero_of_probe {w : ↥(space μ V)}
    (h : ∀ b (f : Cylinder.Test V), ⟪probe μ b f,w⟫ = 0) : w = 0 := by
  have he := project_zero w.val
    (fun f : Cylinder.Test V => (probe_pair w.val false f).symm.trans (h false f))
    (fun f : Cylinder.Test V => (probe_pair w.val true f).symm.trans (h true f))
  rw [starProjection_eq_self_iff.mpr w.property] at he
  exact Subtype.ext he

def probes (μ : FieldLaw) (V : Set (Point 2)) : Set ↥(space μ V) :=
  Set.range (fun p : Bool × Cylinder.Test V => probe μ p.1 p.2)

theorem total (μ : FieldLaw) (V : Set (Point 2)) :
    (span ℝ (probes μ V)).topologicalClosure = ⊤ := by
  apply orthogonal_eq_bot_iff.mp
  rw [orthogonal_closure]
  refine eq_bot_iff.mpr fun w hw => ?_
  rw [Submodule.mem_bot]
  exact eq_zero_of_probe (fun b f =>
    (mem_orthogonal _ _).mp hw _ (subset_span (show probe μ b f ∈ probes μ V from ⟨(b,f),rfl⟩)))

end StressTensor.Native.Fourier
end
