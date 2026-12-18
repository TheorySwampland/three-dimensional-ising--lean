module

public import StressTensor.Joint.Data
import UniqueCFT.Lattice.Signed.Centered
import UniqueCFT.Lattice.Report.Response.PredictionBound
import UniqueCFT.Observation.CellCovariance

/-! A strong shell limit supplies its own domination. Predict from an
inner layer first, then apply the critical relative mixing estimate to
that prediction. The larger shell is uniformly bounded on every spin
configuration, without a lower bound on the mass of individual records. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open UniqueCFT.Report.Response (arm arm_anti arm_pos)
open UniqueCFT.Entropy (readPattern cylinder)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {o : Site} {F : SpinConfiguration → ℝ} {r R : ℕ}

theorem forecast_tower (ν : CriticalState) (hf : SpinLocal (stencil o) F)
    (hr : 1 < r) (hrR : r ≤ R) (σ : SpinConfiguration) :
    recordPrediction ν.val (shell o r) (shell o R) (forecast ν r o F) σ =
      forecast ν R o F σ := by
  let w := readPattern (shell o R) σ
  have hsep := separates_shell ν (s := r) (o := o) (A := stencil o) (B := shell o R)
    (fun _ hy => (mem_stencil.mp hy).trans_lt hr)
    (fun _ hy => hrR.trans (mem_shell.mp hy).ge)
  have hm := spinCov_pattern_right ν (forecast_local ν r o F) w
  have he : spinCov ν (forecast ν r o F) (patternInd w) = spinCov ν F (patternInd w) :=
    spinCov_predict_left ν hsep hf (patternInd_local w)
  have hmean : (∫ τ, forecast ν r o F τ ∂ν.val.toMeasure) = ∫ τ, F τ ∂ν.val.toMeasure :=
    recordPrediction_mean ν _ hf
  rw [he, hmean, spinCov_pattern_right ν hf w] at hm
  exact sub_left_inj.mp (mul_right_cancel₀ (UniqueCFT.Report.pattern_positive ν w).ne' hm.symm)

/-- Inner and outer layers may be arbitrarily far apart. -/
theorem exists_forecast_envelope (ν : CriticalState) :
    ∃ (b : ℕ) (K : ℝ), 2 ≤ b ∧ 0 < K ∧ ∀ (o : Site) (r R : ℕ), 1 < r → b * r ≤ R →
      ∀ (F : SpinConfiguration → ℝ), SpinLocal (stencil o) F →
      ∀ σ, |forecast ν R o F σ| ≤ K * ∫ τ, |forecast ν r o F τ| ∂ν.val.toMeasure := by
  obtain ⟨b,C,hb,hC,h⟩ := exists_prediction_centered ν
  obtain ⟨D,hD,hD'⟩ := UniqueCFT.Wiring.exists_ratio_le_axial ν
  refine ⟨b, C * D + 1, hb, by positivity, ?_⟩
  intro o r R hr hR F hf σ
  have hr0 : 0 < r := by omega
  have hrR : r ≤ R := (Nat.le_mul_of_pos_left r (by omega : 0 < b)).trans hR
  have hd := hD' r R hr0 (hr0.trans_le hrR)
  have he : arm ν R / arm ν r ≤ 1 :=
    (div_le_one (arm_pos ν r)).mpr (arm_anti ν hrR)
  have hd' := hd.trans (mul_le_of_le_one_right hD.le he)
  have hk := (h o r R hr0 hR (shell o r) (shell o R)
    (fun _ hy => (mem_shell.mp hy).le) (fun _ hy => (mem_shell.mp hy).ge)).1
    _ (forecast_local ν r o F) σ
  rw [forecast_tower ν hf hr hrR] at hk
  have hbound := ((abs_sub_abs_le_abs_sub _ _).trans hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hC.le)
      (integral_nonneg (fun _ => abs_nonneg _)))
  have hμ : |∫ τ, forecast ν r o F τ ∂ν.val.toMeasure| ≤ ∫ τ, |forecast ν r o F τ| ∂ν.val.toMeasure :=
    abs_integral_le_integral_abs
  rw [add_mul, one_mul]
  exact (sub_le_iff_le_add.mp hbound).trans (add_le_add le_rfl hμ)

theorem pull_norm_sq (w : Realization ν p a μ) (j : ℕ) (ρ : ℝ)
    (hf : SpinLocal (stencil o) F) :
    ‖pull w j ρ hf‖ ^ 2 =
      ∫ σ, forecast ν (layer ρ (a j)) o F σ ^ 2 ∂ν.val.toMeasure := by

  have he : pull w j ρ hf = Lp.compMeasurePreservingₗᵢ ℝ (w.spin j) (w.measure j)
      (Mirror.reading ν (forecast_local ν (layer ρ (a j)) o F)) := by
    apply Lp.ext
    refine (pull_ae w j ρ hf).trans ?_
    exact ((Lp.coeFn_compMeasurePreserving _ (w.measure j)).trans
      ((w.measure j).quasiMeasurePreserving.ae (Mirror.reading_ae ν
        (forecast_local ν (layer ρ (a j)) o F)))).symm
  rw [he, LinearIsometry.norm_map, Mirror.reading_norm_sq]

theorem forecast_mean_le (w : Realization ν p a μ) (j : ℕ) (ρ : ℝ)
    (hf : SpinLocal (stencil o) F) :
    (∫ σ, |forecast ν (layer ρ (a j)) o F σ| ∂ν.val.toMeasure) ≤ ‖pull w j ρ hf‖ :=
  UniqueCFT.Observation.integral_abs_le_of_sq
    ((forecast_local _ _ _ _).memLp_two ν.val) (norm_nonneg _) (pull_norm_sq w j ρ hf).ge

end StressTensor.Joint
end
