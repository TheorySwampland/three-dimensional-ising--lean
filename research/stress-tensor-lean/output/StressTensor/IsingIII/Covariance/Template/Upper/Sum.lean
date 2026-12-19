module

public import StressTensor.IsingIII.Covariance.Template.Basic
public import StressTensor.Agreement.Expansion
import StressTensor.Experiment.Scale.Translation

/-! Finite-range tensor readings are continuous cylinder functions.
A compact test selects a single finite sum on every configuration. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance.Template.Upper

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor} {r : ℕ}
    {H : Point 2 → Tensor} {a : ℝ} {S : Finset Site}

/-- Each entry is locally constant because its spin coordinates are finite. -/
theorem continuous_entry (hB : IsFixed ν B r) (x : Site) (i j : Fin 3) :
    Continuous (fun σ => B σ x i j) := by
  refine continuous_iff_continuousAt.mpr fun σ => ?_
  have h : ∀ᶠ τ : SpinConfiguration in 𝓝 σ, ∀ y : ↥(box r), τ (y.val + x) = σ (y.val + x) := by
    refine eventually_all.mpr fun y => ?_
    exact (continuous_apply (A := fun _ : Site => Bool) (y.val + x)).continuousAt
      ((isOpen_discrete {σ (y.val + x)}).mem_nhds rfl)
  refine (continuousAt_const (y := B σ x i j)).congr ?_
  filter_upwards [h] with τ hτ
  rw [hB.locality x τ σ (fun y hy => hτ ⟨y, hy⟩)]

theorem continuous_contract (hB : IsFixed ν B r) (x : Site) (A : Tensor) :
    Continuous (fun σ => contract (B σ x) A) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_entry hB x i j).mul continuous_const

theorem templateSum_eq_sum (B : SpinConfiguration → Site → Tensor)
    (hS : ∀ x ∉ S, H (latticePoint a x) = 0) (σ : SpinConfiguration) :
    templateSum B H a σ = ∑ x ∈ S, contract (B σ x) (H (latticePoint a x)) :=
  tsum_eq_sum fun x hx => by simp [hS x hx, contract]

theorem continuous_templateSum (hB : IsFixed ν B r) (ha : 0 < a) (hH : IsTensorTest H) :
    Continuous (templateSum B H a) := by
  obtain ⟨S, hS⟩ := Agreement.finite_tensor ha hH
  rw [funext (templateSum_eq_sum B hS)]
  exact continuous_finsetSum _ fun x _ => continuous_contract hB x _

/-- Centering at the origin transfers to every site by stationarity. -/
theorem integral_entry_zero (hB : IsFixed ν B r) (x : Site) (i j : Fin 3) :
    (∫ σ, B σ x i j ∂ν.val.toMeasure) = 0 := by
  have he := Experiment.Scale.integral_translate ν x (fun σ => B σ 0 i j)
  simpa only [UniqueCFT.Mixing.shiftReading, ← hB.translate, zero_add] using
    he.trans (hB.centered i j)

theorem integral_contract_zero (hB : IsFixed ν B r) (x : Site) (A : Tensor) :
    (∫ σ, contract (B σ x) A ∂ν.val.toMeasure) = 0 := by
  have hi (i j : Fin 3) : Integrable (fun σ => B σ x i j * A i j) ν.val.toMeasure :=
    ((continuous_entry hB x i j).integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _
  unfold contract
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_eq_zero fun i _ => by
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp only [integral_mul_const, integral_entry_zero hB, zero_mul, Finset.sum_const_zero]

theorem integral_templateSum_zero (hB : IsFixed ν B r) (ha : 0 < a) (hH : IsTensorTest H) :
    (∫ σ, templateSum B H a σ ∂ν.val.toMeasure) = 0 := by
  obtain ⟨S, hS⟩ := Agreement.finite_tensor ha hH
  simp only [templateSum_eq_sum B hS]
  rw [integral_finsetSum _ fun x _ =>
    (continuous_contract hB x _).integrable_of_hasCompactSupport (.of_compactSpace _)]
  exact Finset.sum_eq_zero fun x _ => integral_contract_zero hB x _

end StressTensor.IsingIII.Covariance.Template.Upper
