module

public import StressTensor.IsingIII.Collision.Operator
public import StressTensor.IsingIII.Collision.Weak.Limit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrate the m-th derivative as a multilinear form. A compact test
only uses the kernel in its smooth region. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Expansion

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Filter MeasureTheory
open scoped Topology ContDiff

variable {m : ℕ} {φ f : Space → ℝ} {F : ℝ → Space → ℝ}

/-- Weak testing keeps the multilinear structure of the derivative. -/
def form (m : ℕ) (φ f : Space → ℝ) : Space [×m]→L[ℝ] ℝ :=
  ∫ x, φ x • iteratedFDeriv ℝ m f x

theorem integrable_form (m : ℕ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ f x) :
    Integrable (fun x => φ x • iteratedFDeriv ℝ m f x) volume := by
  refine (continuous_of_tsupport ?_).integrable_of_hasCompactSupport hc.smul_right
  intro x hx
  exact hφ.continuous.continuousAt.smul
    ((hf x (tsupport_smul_subset_left φ (iteratedFDeriv ℝ m f) hx)).continuousAt_iteratedFDeriv
      (by simp))

theorem form_apply (v : Fin m → Space) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ f x) :
    form m φ f v = ∫ x, iteratedFDeriv ℝ m f x v * φ x := by
  rw [form, ContinuousMultilinearMap.integral_apply (integrable_form m hφ hc hf)]
  simp only [smul_apply, smul_eq_mul, mul_comm (φ _)]

theorem tendsto_form (v : Fin m → Space) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ f x)
    (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ (F t) x)
    (hu : TendstoUniformlyOn F f (𝓝[>] 0) (tsupport φ)) :
    Tendsto (fun t => form m φ (F t) v) (𝓝[>] 0) (𝓝 (form m φ f v)) := by
  rw [form_apply v hφ hc hf]
  exact (Weak.tendsto v hφ hc hf hF hu).congr' (hF.mono fun _ ht => (form_apply v hφ hc ht).symm)

/-- A linear contraction of the weak form is the weak testing of the
same pointwise contraction. -/
theorem integral_form (P : (Space [×m]→L[ℝ] ℝ) →L[ℝ] ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ f x) :
    P (form m φ f) = ∫ x, φ x • P (iteratedFDeriv ℝ m f x) := by
  rw [form, ← P.integral_comp_comm (integrable_form m hφ hc hf)]
  simp only [map_smul]

end StressTensor.IsingIII.Collision.Expansion
end
