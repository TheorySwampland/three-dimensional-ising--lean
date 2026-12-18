module

public import StressTensor.KernelScale.Motion
public import StressTensor.Kernel.Layer

/-! Transport of predicted readings. Normalization may vary freely with
the mesh, and convergence is required only for the predicted readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling UniqueCFT.Mixing UniqueCFT.Transfer
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open StressTensor.Kernel (lift lift_ae surface forecast)
open StressTensor.Mirror (reading reading_ae Q Q_ae rim mem_rim)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {z : Point 2} {c t : ℕ → ℝ}
    {S : ℕ → Finset Site} {F : ℕ → SpinConfiguration → ℝ} {x : Lp ℝ 2 μ.toMeasure}

private theorem reading_mul (ν : CriticalState) {W : Finset Site}
    {H G : SpinConfiguration → ℝ} (hH : SpinLocal W H) (hG : SpinLocal W G)
    (b : ℝ) (he : ∀ σ, G σ = b * H σ) :
    reading ν hG = b • reading ν hH := by
  apply Lp.ext
  filter_upwards [reading_ae ν hG, reading_ae ν hH, Lp.coeFn_smul b (reading ν hH)]
    with σ hg hh hs
  rw [hs, Pi.smul_apply, smul_eq_mul, hg, hh, he]

theorem shift_limit_smul (r : Realization ν p a μ)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 z))
    (hF : ∀ j, SpinLocal (S j) (F j))
    (h : Tendsto (fun j => c j • lift r j (reading ν (hF j))) atTop (𝓝 (bulkMap μ x))) :
    Tendsto (fun j => c j • lift r j (reading ν ((hF j).shift (o j)))) atTop
      (𝓝 (bulkMap μ (shiftLp r.limit z x))) := by
  have hG (j) : SpinLocal (S j) (fun σ => c j * F j σ) :=
    fun σ τ hστ => congrArg (c j * ·) (hF j σ τ hστ)
  have h' : Tendsto (fun j => lift r j (reading ν (hG j))) atTop (𝓝 (bulkMap μ x)) := by
    refine h.congr fun j => ?_
    rw [reading_mul ν (hF j) (hG j) (c j) (fun _ => rfl), map_smul]
  refine (shift_limit r ho hG h').congr fun j => ?_
  rw [reading_mul ν ((hF j).shift (o j)) ((hG j).shift (o j)) (c j)
    (fun _ => rfl), map_smul]

theorem shift_rim (a : ℕ → ℝ) (o : ℕ → Site) (t : ℝ) (j : ℕ) :
    translate (o j) (rim (t / a j)) = surface a o t j := by
  ext i
  rw [mem_translate, mem_rim, mem_shell]

theorem shift_forecast_eq (r : Realization ν p a μ) (o : ℕ → Site)
    (t : ℝ) (j : ℕ) {W : Finset Site} {H : SpinConfiguration → ℝ} (hH : SpinLocal W H) :
    forecast r o t j (lift r j (reading ν (hH.shift (o j)))) =
      lift r j (reading ν ((recordPrediction_local ν.val W (rim (t/a j)) H).shift (o j))) := by
  apply Lp.ext
  refine (spin_projection_predicts (r.measure j) (surface a o t j) (hH.shift (o j))
    (lift_ae r j (reading_ae ν (hH.shift (o j))))).trans ?_
  refine Filter.EventuallyEq.trans ?_ (lift_ae r j (reading_ae ν
    ((recordPrediction_local ν.val W (rim (t/a j)) H).shift (o j)))).symm
  simp only [shift_recordPrediction ν (o j) (rim (t/a j)) hH, shift_rim, Filter.EventuallyEq.rfl]

/-- Transfer from a prediction on the original rim to one on a
translated surface. No estimate on the unprojected vector is used. -/
theorem shift_prediction_limit (r : Realization ν p a μ)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 z))
    (hF : ∀ j, SpinLocal (S j) (F j))
    (h : Tendsto (fun j => c j • lift r j (Q ν (t j / a j) (reading ν (hF j))))
      atTop (𝓝 (bulkMap μ x))) :
    Tendsto (fun j => c j • forecast r o (t j) j (lift r j (reading ν ((hF j).shift (o j)))))
      atTop (𝓝 (bulkMap μ (shiftLp r.limit z x))) := by
  let hP (j) := recordPrediction_local ν.val (S j) (rim (t j / a j)) (F j)
  have he (j) : Q ν (t j / a j) (reading ν (hF j)) = reading ν (hP j) :=
    Lp.ext ((Q_ae ν _ (hF j)).trans (reading_ae ν (hP j)).symm)
  simp only [he] at h
  refine (shift_limit_smul r ho hP h).congr fun j => ?_
  rw [shift_forecast_eq r o (t j) j (hF j)]

end StressTensor.KernelScale
end
