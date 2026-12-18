module

public import StressTensor.Mirror.Noise.Main
public import UniqueCFT.Observation.CellFluctuation

/-! The noise and the score are allowed to use the same random data.
Cauchy–Schwarz at each spin configuration and the exact Gaussian second
moment retain the full detector norm, with no volume factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (L2Bound)
open StressTensor.Affine (noisy strength Space)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {E : Finset Site} {s : ℕ} {x : Site}
    {A : Tensor} {B : ℝ}

theorem noiseLeg_sub (ν : CriticalState) (E : Finset Site) (s : ℕ) (x : Site)
    (A : Tensor) (w v : Site → ℝ) :
    noiseLeg ν E s x A (w-v) = noiseLeg ν E s x A w - noiseLeg ν E s x A v := by
  funext σ
  simp only [noiseLeg, Pi.sub_apply, detector_sub, inner_sub_left, mul_sub]
  exact integral_sub (noiseLeg_integrable ν E s x A w σ) (noiseLeg_integrable ν E s x A v σ)

theorem noiseLeg_square (ν : CriticalState) (E : Finset Site) (s : ℕ) (x : Site)
    (A : Tensor) (w : Site → ℝ) (σ : SpinConfiguration) :
    (noiseLeg ν E s x A w σ)^2 ≤
      (∫ u, (noisy ν E s x A σ u)^2 ∂noise E) * ‖detector E (strength ν s) w‖^2 := by
  have hp : MeasurePreserving Prod.fst (noise E) (stdGaussian (Space E)) :=
    measurePreserving_fst
  have hd := L2Bound.of_gaussian_projection hp (detector E (strength ν s) w)
  have hi : MemLp (noisy ν E s x A σ) 2 (noise E) := fluctuation_memLp _ _ _ _ _ _ _ _
  exact (Contact.cauchy_sq hi hd.memLp).trans
    (mul_le_mul_of_nonneg_left hd.integral_le (integral_nonneg fun _ => sq_nonneg _))

theorem noiseLeg_level (h : L2Bound (ν.val.toMeasure.prod (noise E))
    (fun p => noisy ν E s x A p.1 p.2) B) (w : Site → ℝ) :
    Contact.Level ν (noiseLeg ν E s x A w) 1 (B * ‖detector E (strength ν s) w‖) := by
  have hl := noiseLeg_local ν E s x A w
  refine ⟨⟨_, hl⟩, mul_nonneg h.nonneg (norm_nonneg _), ?_⟩
  simp only [pow_one, mul_pow]
  have he := h.integral_le
  rw [integral_prod _ h.memLp.integrable_sq] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  rw [← integral_mul_const]
  exact integral_mono (hl.square.integrable ν.val)
    (h.memLp.integrable_sq.integral_prod_left.mul_const _)
    (noiseLeg_square ν E s x A w)

end StressTensor.Ward
end
