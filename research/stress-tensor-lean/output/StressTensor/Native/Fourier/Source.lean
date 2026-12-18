module

public import StressTensor.Native.Fourier.Build
import NonzeroQFT.Magnetization

/-! Pass from a single mesh of bounded linear microscopic sources in
the physical normalization to an exterior tensor form. Linearity of
the limits is proved from the original expectations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {Δ : ℝ} {E : ExteriorForm μ} {l : Values}
    {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {u : ℕ → Tensor →ₗ[ℝ] Mirror.Ambient ν}

private theorem raw_linear (ν : CriticalState) (z : ℝ → NormalizationFactor)
    {t : ℝ} (ht : 0 < t) (b : Bool) (f : RealTest) :
    ∃ D : Mirror.Ambient ν →L[ℝ] ℝ, ∀ X, D X =
      ∫ σ, X σ * wave b ((z t : ℝ) * rawMagnetization t σ f) ∂ν.val.toMeasure := by
  have hm : Measurable (fun σ => wave b ((z t : ℝ) * rawMagnetization t σ f)) :=
    (wave_continuous b).measurable.comp (measurable_const.mul
      ((continuous_eval_const f).measurable.comp (continuous_rawMagnetization ht).measurable))
  have hi : MemLp (fun σ => wave b ((z t : ℝ) * rawMagnetization t σ f)) 2 ν.val.toMeasure :=
    MemLp.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact wave_bound _ _)
  refine ⟨innerSL ℝ (hi.toLp _), fun X => ?_⟩
  change ⟪hi.toLp _,X⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp] with σ he
  rw [he, Real.inner_apply, mul_comm]

theorem linear_of_source (ha : IsVanishingMesh a)
    (h : ∀ A, ZMomentLimit z a (fun n => u n A) (l A)) : Linear l := by
  have hpair (b : Bool) (f : UnitTest) :
      ∃ D : ℕ → Mirror.Ambient ν →L[ℝ] ℝ,
        ∀ A, Tendsto (fun n => D n (u n A)) atTop (𝓝 (l A b f)) := by
    choose D hD using fun n => raw_linear ν z (ha.1 n) b f.val
    exact ⟨D, fun A => (h A b f).congr fun n => (hD n _).symm⟩
  constructor
  · intro A B b f
    obtain ⟨D,hD⟩ := hpair b f
    exact tendsto_nhds_unique (hD (A+B)) (((hD A).add (hD B)).congr fun n => by
      rw [map_add, map_add])
  intro c A b f
  obtain ⟨D,hD⟩ := hpair b f
  exact tendsto_nhds_unique (hD (c • A)) (((hD A).const_mul c).congr fun n => by
    rw [map_smul, map_smul, smul_eq_mul])

theorem form_of_source (hlim : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) (h : ∀ A, ZMomentLimit z a (fun n => u n A) (l A))
    (hb : ∀ A, ∃ C : ℝ, ∀ᶠ n in atTop, ‖u n A‖ ≤ C)
    (hu : ∀ A, Supported a (fun n => u n A)) :
    ∃ E : ExteriorForm (Probe.law μ p), Matches E (rescale (Joint.probeScale μ p)⁻¹ l) := by
  apply exists_form ((linear_of_source ha h).rescale _)
  intro A
  obtain ⟨_,hC⟩ := hb A
  obtain ⟨X,_,hi,hX⟩ := (h A).localized hlim p ha hC (hu A)
  exact ⟨X,hi,hX⟩

end StressTensor.Native.Fourier
end
