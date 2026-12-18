module

public import StressTensor.Unit.Main
import Mathlib.Tactic.Linarith

/-! The scalar trace contribution at the affine cell. This is unit (9)
on the full class of symmetric matrix tests required for a single stress
insertion. No trace is added to the microscopic template. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Mirror StressTensor.Contact
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {K : MixedKernel}
    {P : Tensor → Cell} {ℓ : ℝ × ℝ} {τ : ℝ} {L : ℝ → ℝ × ℝ}

/-- Linear combination of cells after projection to the *same* finite
spin record. The two inner cells need not have identical support radii. -/
theorem Cell.Covariant.exterior_sub (h : Cell.Covariant P)
    (ν : CriticalState) (A B : Tensor) (c S t : ℝ) :
    (P (A - c • B)).exterior ν S t = (P A).exterior ν S t - c • (P B).exterior ν S t := by
  have he : reading ν ((P (A - c • B)).support S) =
      reading ν ((P A).support S) - c • reading ν ((P B).support S) := by
    apply Lp.ext
    filter_upwards [reading_ae ν ((P (A - c • B)).support S), reading_ae ν ((P A).support S),
      reading_ae ν ((P B).support S),
      Lp.coeFn_sub (reading ν ((P A).support S)) (c • reading ν ((P B).support S)),
      Lp.coeFn_smul c (reading ν ((P B).support S))] with σ hx ha hb hu hv
    rw [hx, hu, Pi.sub_apply, hv, Pi.smul_apply, ha, hb, sub_eq_add_neg,
      ← neg_smul, h.add, h.smul, Pi.add_apply, Pi.smul_apply, neg_smul, sub_eq_add_neg]
  rw [Cell.exterior, forecast, he, map_sub, map_smul]
  rfl

theorem forecast_project (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor) (t : ℝ) :
    forecast ν ((template_cubic ℓ).local_contract (A - (A.trace / 3) • (1 : Tensor))) t =
      forecast ν ((template_cubic ℓ).local_contract A) t := by
  unfold forecast
  apply congrArg (Q ν t)
  apply Lp.ext
  filter_upwards [reading_ae ν ((template_cubic ℓ).local_contract
      (A - (A.trace / 3) • (1 : Tensor))), reading_ae ν ((template_cubic ℓ).local_contract A)]
    with σ hp ha
  rw [hp, ha]
  exact contract_traceless_part ℓ σ 0 A

theorem Approximation.project (h : Approximation ν P ℓ τ) (hc : Cell.Covariant P)
    {A : Tensor} (hs : A.IsSymm) :
    ExteriorEstimate (fun S t => (P A).exterior ν S t -
        (A.trace / 3) • (P 1).exterior ν S t)
      (forecast ν ((template_cubic ℓ).local_contract A)) (fun _ => 1) τ := by
  have hu : (A - (A.trace / 3) • (1 : Tensor)).IsSymm := by
    show (A - (A.trace / 3) • (1 : Tensor)).transpose = _
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hs.eq]
  have ht : (A - (A.trace / 3) • (1 : Tensor)).trace = 0 := by
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  intro ρ hρ
  obtain ⟨N, hN, he⟩ := h _ hu ht ρ hρ
  refine ⟨N, hN, ?_⟩
  filter_upwards [he] with R hR S hS hs'
  have hh := hR S hS hs'
  rwa [hc.exterior_sub, forecast_project] at hh

theorem Calibrated.projected_error (h : Calibrated ν z L K P τ ℓ)
    (hc : Cell.Covariant P) {A : Tensor} (hs : A.IsSymm) {ρ : ℝ} (hp : 0 < ρ) :
    Tendsto (fun R : ℝ => R ^ 3 * ‖(P A).exterior ν R (ρ * R) -
      (A.trace / 3) • (P 1).exterior ν R (ρ * R) -
      forecast ν ((template_cubic ℓ).local_contract A) (ρ * R)‖) atTop (𝓝 0) := by
  simpa only [one_smul] using (h.approximation.project hc hs).scaled
    (S := fun R => R) h.power hp
    ((eventually_ge_atTop 0).mono fun _ hr => ⟨le_rfl, by linarith only [hr]⟩)

end StressTensor.Unit
end
