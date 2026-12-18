module

public import StressTensor.Local.Screen.Main
import Mathlib.Tactic.Ring

/-! Likelihood ratios for two reports on the same padded window. A
coordinate contributes to the spin dependence only through the product
of its amplitude and its reported value. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing UniqueCFT.Observation
open StressTensor.Local.Screen
open scoped RealInnerProductSpace

variable {D : Finset Site} {b c : Site → ℝ} {y z : Space D}

/-- Two model fields differ only at sites of T. -/
def DiffersOn (T : Finset Site) (b c : Site → ℝ) (y z : Space D) : Prop :=
  ∀ i : ↥D, i.val ∉ T → b i.val * y i = c i.val * z i

theorem likelihood_pos (σ : SpinConfiguration) : 0 < likelihood D b y σ :=
  Gaussian.kernel_pos _ _

theorem rawSignal_norm_sq (D : Finset Site) (b : Site → ℝ) (σ : SpinConfiguration) :
    ‖rawSignal D b σ‖ ^ 2 = ∑ i : ↥D, b i.val ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : spinValue σ i.val ^ 2 = 1 := by cases e : σ i.val <;> simp [spinValue, e]
  simp only [rawSignal, WithLp.ofLp_toLp, mul_pow, h, mul_one]

theorem likelihood_ratio (D : Finset Site) (b c : Site → ℝ) (y z : Space D)
    (σ : SpinConfiguration) :
    likelihood D c z σ / likelihood D b y σ =
      Real.exp ((∑ i : ↥D, (c i.val * z i - b i.val * y i) * spinValue σ i.val) -
        ((∑ i : ↥D, c i.val ^ 2) / 2 - (∑ i : ↥D, b i.val ^ 2) / 2)) := by
  rw [likelihood, likelihood, Gaussian.kernel, Gaussian.kernel, ← Real.exp_sub,
    rawSignal_norm_sq, rawSignal_norm_sq, sub_sub_sub_comm, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Real.inner_apply, rawSignal, WithLp.ofLp_toLp]
  ring

theorem DiffersOn.ratio_local {T : Finset Site} (h : DiffersOn T b c y z) :
    SpinLocal T (fun σ => likelihood D c z σ / likelihood D b y σ) := by
  intro σ τ he
  dsimp only
  rw [likelihood_ratio, likelihood_ratio]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ T
  · simp only [spinValue, he _ hi]
  rw [h i hi, sub_self, zero_mul, zero_mul]

theorem DiffersOn.symm {T : Finset Site} (h : DiffersOn T b c y z) :
    DiffersOn T c b z y :=
  fun i hi => (h i hi).symm

theorem ratio_weight (D : Finset Site) (b c : Site → ℝ) (y z : Space D)
    (σ : SpinConfiguration) :
    (likelihood D c z σ / likelihood D b y σ) * likelihood D b y σ = likelihood D c z σ :=
  div_mul_cancel₀ _ (likelihood_pos σ).ne'

theorem expect_sub_abs {a b p q d : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : |a * p - b * q| ≤ d * b * q) :
    |a / q - b / p| ≤ d * (b / p) := by
  rw [div_sub_div _ _ hq.ne' hp.ne', abs_div, abs_of_pos (mul_pos hq hp),
    div_le_iff₀ (mul_pos hq hp), ← mul_div_assoc, ← mul_assoc, mul_right_comm,
    div_mul_cancel₀ _ hp.ne', mul_comm q b]
  exact h

end StressTensor.Affine.Locality
end
