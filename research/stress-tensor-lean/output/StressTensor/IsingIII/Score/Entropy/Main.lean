module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition
import StressTensor.IsingIII.Score.Family.Select
import StressTensor.IsingIII.Score.Family.Realize
import StressTensor.IsingIII.Score.Entropy.Small
import StressTensor.IsingIII.Score.Entropy.Young
import Mathlib.Tactic.Positivity

/-! The entropy obstruction. The exponential parameter is chosen first,
the number of pairs second, and the common window scale third. For the
lattice assertion only the mesh varies after these choices. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy

open QFTInfra.Foundation MeasureTheory Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.IsingIII.Score
open scoped Topology

/-- No centered magnetic representative with a finite logarithmic
moment can realize the two-field response of a nonzero displacement. -/
theorem no_integrable_score (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0) :
    ¬ ∃ Y : TemperedField → ℝ, Integrable Y μ.toMeasure ∧
      Integrable (fun φ => |Y φ| * Real.log (1 + |Y φ|)) μ.toMeasure ∧
      (∫ φ, Y φ ∂μ.toMeasure) = 0 ∧
      ∀ f g : RealTest, IsCompactFamily ![f, g] →
        (∫ φ, Y φ * (φ f * φ g) ∂μ.toMeasure) = response μ Δ v f g := by
  rintro ⟨Y, hY, hE, h0, hw⟩
  obtain ⟨c, B, hc, hB, hf⟩ := exists_family h hv hn
  let M := ∫ φ, |Y φ| * Real.log (1 + |Y φ|) ∂μ.toMeasure
  obtain ⟨t, ht⟩ := exists_gt (max 0 ((M + 2) / c))
  obtain ⟨ht, hM⟩ := max_lt_iff.mp ht
  obtain ⟨m, hm, he⟩ := ((eventually_gt_atTop 0).and (average_exponential B t hB ht)).exists
  obtain ⟨F, G, hg⟩ := hf m hm
  have hctrl := hg.field_control h hB hm
  obtain ⟨hi, hb, hp⟩ := he _ _ _ hctrl
  have hs := entropy_pairing _ _ _ Y hY hE h0 ht hi hb hp
    hctrl.measurable_left hctrl.measurable_right
  have heq (i : Fin m) :
      (∫ φ, Y φ * (fieldRead (F i) φ * fieldRead (G i) φ) ∂μ.toMeasure) =
        response μ Δ v (F i) (G i) := hw _ _ (hg.compact i)
  simp only [heq] at hs
  exact ((div_lt_iff₀ hc).mp hM).not_ge
    ((mul_le_mul_of_nonneg_left hg.lower ht.le).trans hs)

/-- Pairwise convergence alone forces the logarithmic moment to diverge
on the full mesh, without spatial or polynomial restrictions on the score. -/
theorem tendsto_score_entropy (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0)
    (Y : ℝ → SpinConfiguration → ℝ)
    (hY : ∀ᶠ a in 𝓝[>] (0 : ℝ), Integrable (Y a) ν.val.toMeasure ∧
      Integrable (fun σ => |Y a σ| * Real.log (1 + |Y a σ|)) ν.val.toMeasure ∧
      (∫ σ, Y a σ ∂ν.val.toMeasure) = 0)
    (hw : ∀ f g : RealTest, IsCompactFamily ![f, g] →
      Tendsto (fun a => ∫ σ, Y a σ * (((z a : ℝ) * rawMagnetization a σ f) *
        ((z a : ℝ) * rawMagnetization a σ g)) ∂ν.val.toMeasure)
        (𝓝[>] 0) (𝓝 (response μ Δ v f g))) :
    Tendsto (fun a => ∫ σ, |Y a σ| * Real.log (1 + |Y a σ|) ∂ν.val.toMeasure)
      (𝓝[>] 0) atTop := by
  obtain ⟨c, B, hc, hB, hf⟩ := exists_family h hv hn
  refine tendsto_atTop.mpr fun M => ?_
  obtain ⟨t, ht⟩ := exists_gt (max 0 ((M + 2) / (c / 2)))
  obtain ⟨ht, hM⟩ := max_lt_iff.mp ht
  obtain ⟨m, hm, he⟩ := ((eventually_gt_atTop 0).and
    (average_exponential (B + 1) t (by positivity) ht)).exists
  obtain ⟨F, G, hg⟩ := hf m hm
  filter_upwards [hg.mesh_control h hB hm, hg.mesh_lower (ν := ν) (z := z) hc Y hw, hY]
    with a hctrl hlo hYa
  obtain ⟨hi, hb, hp⟩ := he _ _ _ hctrl
  have hs := entropy_pairing _ _ _ (Y a) hYa.1 hYa.2.1 hYa.2.2 ht hi hb hp
    hctrl.measurable_left hctrl.measurable_right
  have hle := (mul_le_mul_of_nonneg_left hlo ht.le).trans hs
  exact (add_le_add_iff_right 2).mp (((div_lt_iff₀ (half_pos hc)).mp hM).le.trans hle)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy
