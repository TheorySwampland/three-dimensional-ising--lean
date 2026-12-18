module

public import StressTensor.Ward.NoiseLeg
public import StressTensor.Affine.Size

/-! Linearity in the affine velocity before the common detector noise
is integrated. The two terms are integrable by Gaussian second moments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open StressTensor.Affine (noisy label origin strength velocity Space)
open scoped RealInnerProductSpace

variable (ν : CriticalState) (E : Finset Site) (s : ℕ) (x : Site)
    (A : Tensor) (w : Site → ℝ)

theorem noiseLeg_local : SpinLocal E (noiseLeg ν E s x A w) := by
  intro σ τ he
  unfold noiseLeg noisy
  simp only [fluctuation_local _ _ _ _ _ _ _ σ τ he]

theorem noiseLeg_integrable (σ : SpinConfiguration) :
    Integrable (fun u : Noise E => noisy ν E s x A σ u *
      ⟪detector E (strength ν s) w, u.1⟫) (noise E) := by
  have hp : MeasurePreserving Prod.fst (noise E) (stdGaussian (Space E)) :=
    measurePreserving_fst
  have hi : MemLp (fun u : Noise E => ⟪detector E (strength ν s) w, u.1⟫) 2 (noise E) :=
    (IsGaussian.memLp_dual (stdGaussian (Space E))
      (innerSL ℝ (detector E (strength ν s) w)) 2 (by simp)).comp_measurePreserving hp
  exact (fluctuation_memLp ν E _ _ _ _ _ σ).integrable_mul hi

theorem noiseLeg_add (B : Tensor) : noiseLeg ν E s x (A+B) w =
    noiseLeg ν E s x A w + noiseLeg ν E s x B w := by
  funext σ
  have he (u : Noise E) : noisy ν E s x (A+B) σ u =
      noisy ν E s x A σ u + noisy ν E s x B σ u := by
    unfold noisy
    rw [Affine.velocity_add, ← fluctuation_add, add_zero]
  simp only [noiseLeg, Pi.add_apply, he, add_mul]
  exact integral_add (noiseLeg_integrable ν E s x A w σ) (noiseLeg_integrable ν E s x B w σ)

theorem noiseLeg_smul (c : ℝ) : noiseLeg ν E s x (c • A) w =
    c • noiseLeg ν E s x A w := by
  funext σ
  have he (u : Noise E) : noisy ν E s x (c • A) σ u =
      c * noisy ν E s x A σ u := by
    unfold noisy
    rw [Affine.velocity_smul, ← fluctuation_smul, smul_zero]
  simp only [noiseLeg, Pi.smul_apply, smul_eq_mul, he, mul_assoc, integral_const_mul]

def noiseMap (w : Site → ℝ) : Tensor →ₗ[ℝ] (SpinConfiguration → ℝ) where
  toFun A := noiseLeg ν E s x A w
  map_add' A B := noiseLeg_add ν E s x A w B
  map_smul' c A := noiseLeg_smul ν E s x A w c

end StressTensor.Ward
end
