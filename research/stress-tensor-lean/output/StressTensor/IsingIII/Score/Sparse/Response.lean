module

public import StressTensor.IsingIII.Score.Sparse.Smeared
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import StressTensor.Ward.Test
import StressTensor.IsingIII.Score.Entropy.Main
import StressTensor.IsingIII.Score.Power.Main
import StressTensor.IsingIII.Score.Power.Entropy
import Mathlib.Tactic.FinCases

/-! Compare the sparse realization with the entropy obstruction. The
same random variables that vanish with high probability realize the
two magnetic contacts of every compact velocity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped ENNReal

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {r : ℝ → ℕ} {W : Weight}
    {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ C : ℝ} {T : StressInsertion}
variable {R : WightmanFamily 2} {v : Fin 3 → RealTest}

theorem Matches.strain_response (h : Matches ν ℓ r W) (hW : IsLocalWeight r W)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hv : IsCompactFamily v)
    (f g : RealTest) (hfg : IsCompactFamily ![f, g]) :
    Tendsto (fun a => ∫ σ, tested ℓ W (strain v) a σ *
        (((z a : ℝ) * rawMagnetization a σ f) * ((z a : ℝ) * rawMagnetization a σ g))
        ∂ν.val.toMeasure)
      (𝓝[>] 0) (𝓝 (Probability.response μ Δ v f g)) := by
  have ht := h.tendsto_smeared hW hT 2 ![f, g] hfg _ (Ward.strain_test hv)
  have he₀ : Function.update ![f, g] 0 (wardTest Δ v f) = ![wardTest Δ v f, g] := by
    funext i
    fin_cases i <;> rfl
  have he₁ : Function.update ![f, g] 1 (wardTest Δ v g) = ![f, wardTest Δ v g] := by
    funext i
    fin_cases i <;> rfl
  rw [hT.ward 2 ![f, g] hfg v hv] at ht
  simpa only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    he₀, he₁, Probability.response] using ht

theorem Matches.strain_memLp (h : Matches ν ℓ r W) (hW : IsLocalWeight r W)
    (z : ℝ → NormalizationFactor) (hv : IsCompactFamily v) (q : ℝ≥0∞) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), MemLp (tested ℓ W (strain v) a) q ν.val.toMeasure ∧
      (∫ σ, tested ℓ W (strain v) a σ ∂ν.val.toMeasure) = 0 := by
  have hH := Ward.strain_test hv
  filter_upwards [h.centered hW z hH, self_mem_nhdsWithin] with a he ha
  exact ⟨(hW.continuous_tested ℓ ha hH.1).memLp_of_hasCompactSupport (.of_compactSpace _), he⟩

/-- The logarithmic moment diverges along the full positive mesh. -/
theorem Matches.strain_entropy (h : Matches ν ℓ r W) (hW : IsLocalWeight r W)
    (hmag : IsMagneticCFTLimit ν z μ R Δ) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hv : IsCompactFamily v) (hn : v ≠ 0) :
    Tendsto (fun a => ∫ σ, |tested ℓ W (strain v) a σ| *
      Real.log (1 + |tested ℓ W (strain v) a σ|) ∂ν.val.toMeasure)
      (𝓝[>] (0 : ℝ)) atTop := by
  refine Probability.Entropy.tendsto_score_entropy ν z μ R Δ hmag v hv hn
    (tested ℓ W (strain v)) ?_ (h.strain_response hW hT hv)
  filter_upwards [h.strain_memLp hW z hv (ENNReal.ofReal 2)] with a ha
  obtain ⟨hi, he⟩ := entropy_of_power (by norm_num : (1 : ℝ) < 2) ha.1
  exact ⟨hi, he, ha.2⟩

/-- All Lᵠ norms with q strictly larger than one diverge on this very family. -/
theorem Matches.strain_norm (h : Matches ν ℓ r W) (hW : IsLocalWeight r W)
    (hmag : IsMagneticCFTLimit ν z μ R Δ) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hv : IsCompactFamily v) (hn : v ≠ 0) {q : ℝ≥0∞} (hq : 1 < q) :
    Tendsto (fun a => lpNorm (tested ℓ W (strain v) a) q ν.val.toMeasure) (𝓝[>] 0) atTop :=
  tendsto_score_norm hmag hv hn hq _ (h.strain_memLp hW z hv q) (h.strain_response hW hT hv)

end StressTensor.IsingIII.Score.Sparse
end
