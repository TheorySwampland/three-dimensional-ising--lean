module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
public import Mathlib.MeasureTheory.Function.L2Space

/-! Magnetic pair observables on the original spin law. Pulling back the
mixed moments along the field map preserves the normalization of the
magnetic witness and supplies square integrability on the same meshes. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

/-- Product of two readings of the same rescaled magnetization field. -/
def meshPair (z : ℝ → NormalizationFactor) (a : ℝ) (f g : RealTest)
    (σ : SpinConfiguration) : ℝ :=
  ((z a : ℝ) * rawMagnetization a σ f) * ((z a : ℝ) * rawMagnetization a σ g)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

private theorem mesh_moment (h : IsMagneticCFTLimit ν z μ R Δ) {n : ℕ} (f : Fin n → RealTest) :
    (∀ᶠ a in 𝓝[>] (0 : ℝ), Integrable
      (fun σ => ∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) ν.val.toMeasure) ∧
    Tendsto (fun a => ∫ σ, ∏ i, (z a : ℝ) * rawMagnetization a σ (f i) ∂ν.val.toMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (mixedMoment μ f)) := by
  obtain ⟨_, hi, ht⟩ := h.1.2 n f
  have hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), Integrable
      (fun σ => ∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) ν.val.toMeasure ∧
      mixedMoment (rescaledFieldLaw ν a (z a)) f =
        ∫ σ, ∏ i, (z a : ℝ) * rawMagnetization a σ (f i) ∂ν.val.toMeasure := by
    filter_upwards [h.1.1.1, hi] with a ha hia
    change IsMagnetizationAtMesh a at ha
    simp only [id_eq, rescaledFieldLaw, ProbabilityMeasure.toMeasure_map] at hia
    have hm := (ha.measurable_smul (z a)).aemeasurable (μ := ν.val.toMeasure)
    constructor
    · simpa only [Function.comp_def, smul_apply, smul_eq_mul] using hia.comp_aemeasurable hm
    rw [mixedMoment, rescaledFieldLaw, ProbabilityMeasure.toMeasure_map,
      integral_map hm hia.aestronglyMeasurable]
    simp only [smul_apply, smul_eq_mul]
  exact ⟨hp.mono fun _ ha => ha.1, ht.congr' (hp.mono fun _ ha => ha.2)⟩

theorem mesh_two (h : IsMagneticCFTLimit ν z μ R Δ) (f g : RealTest) :
    Tendsto (fun a => ∫ σ, meshPair z a f g σ ∂ν.val.toMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (mixedMoment μ ![f, g])) := by
  simpa [meshPair, Fin.prod_univ_two] using (mesh_moment h ![f, g]).2

theorem mesh_four (h : IsMagneticCFTLimit ν z μ R Δ) (f g u v : RealTest) :
    Tendsto (fun a => ∫ σ, meshPair z a f g σ * meshPair z a u v σ ∂ν.val.toMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (mixedMoment μ ![f, g, u, v])) := by
  simpa [meshPair, Fin.prod_univ_four, mul_assoc] using (mesh_moment h ![f, g, u, v]).2

theorem mesh_memLp (h : IsMagneticCFTLimit ν z μ R Δ) (f g : RealTest) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), MemLp (meshPair z a f g) 2 ν.val.toMeasure := by
  filter_upwards [(mesh_moment h ![f, g]).1, (mesh_moment h ![f, g, f, g]).1] with a h₂ h₄
  have hi : Integrable (meshPair z a f g) ν.val.toMeasure := by
    unfold meshPair
    simpa [Fin.prod_univ_two] using h₂
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  simpa [meshPair, sq, Fin.prod_univ_four, mul_assoc] using h₄

end StressTensor.IsingIII.Score
end
