module

public import StressTensor.KernelScale.CubeLift
public import StressTensor.KernelScale.Permute

/-! The strong exterior limit at a single polarization transfers to
each coordinate permutation with a specified representative in the
same field law. The magnetic probe itself need not be symmetric. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer UniqueCFT.Mixing UniqueCFT.Coupling
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.Joint (layer pull pull_ae stress stress_local forecast forecast_local)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {L : ℝ → ℝ × ℝ} {A : Tensor} {B : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}

theorem AtPolarization.relabel (h : AtPolarization ν p μ L A B) {b : ℕ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p b μ) (g : Cube) (hg : ∀ i, g.reverse i = false) :
    AtPolarization ν p μ L (Unit.permute g A)
      (fun x ρ => cubeMap hμ g (B ((g⁻¹).act x) ρ)) := by
  intro a r x o ho ρ hρ
  let q (j : ℕ) := g.site.symm (o j)
  have hq : Tendsto (fun j => latticePoint (a j) (q j)) atTop (𝓝 ((g⁻¹).act x)) := by
    have ht := ((g⁻¹).rigid.motion.continuous.tendsto x).comp ho
    simp only [Function.comp_def, Cube.rigid_apply, Cube.site_point] at ht
    exact ht
  let F (j : ℕ) := stress (L (a j)⁻¹) (a j) (q j) A
  let G (j : ℕ) := stress (L (a j)⁻¹) (a j) (o j) (Unit.permute g A)
  have he (j) (σ : SpinConfiguration) :
      forecast ν (layer ρ (a j)) (o j) (G j) σ =
        forecast ν (layer ρ (a j)) (q j) (F j) (σ ∘ g.site) := by
    have hp := forecast_relabel ν g (q j) (layer ρ (a j))
      (stress_local (L (a j)⁻¹) (a j) (q j) A)
      (stress_local _ _ _ (Unit.permute g A))
      (stress_permute _ _ g hg (q j) A)
    rw [show g.site (q j) = o j from g.site.apply_symm_apply _] at hp
    exact congrFun hp σ
  exact cube_limit r hμ g (fun j => forecast_local ν _ (q j) (F j))
    (fun j => forecast_local ν _ (o j) (G j)) he
    (fun j => pull_ae r j ρ (stress_local (L (a j)⁻¹) (a j) (q j) A))
    (fun j => pull_ae r j ρ (stress_local (L (a j)⁻¹) (a j) (o j) (Unit.permute g A)))
    (h r _ q hq ρ hρ)

theorem AtPolarization.permute (h : AtPolarization ν p μ L A B)
    (hl : IsFullScalingLimit ν p μ) (g : Cube) (hg : ∀ i, g.reverse i = false) :
    ∃ B', AtPolarization ν p μ L (Unit.permute g A) B' := by
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  exact ⟨_, AtPolarization.relabel h
    (hl.isSubsequentialScalingLimit (a := a) ⟨ha,ht⟩) g hg⟩

end StressTensor.KernelScale
end
