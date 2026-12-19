module

public import StressTensor.IsingIII.Score.Sparse.Main
public import StressTensor.IsingIII.Score.Sparse.MovingLimit
public import StressTensor.IsingIII.Score.Sparse.Response
public import StressTensor.IsingIII.Score.Sparse.Tight
public import StressTensor.IsingIII.Score.Sparse.SymmetryCenter
public import StressTensor.IsingIII.Score.Sparse.Growth

/-! One realization simultaneously preserves the fixed-degree contacts
and separated kernels and has tight tested laws on all positive meshes.
For a nontrivial strain it nevertheless has divergent logarithmic moment
and divergent Lᵠ norms. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped ENNReal

/-- The mesh-dependent weight is chosen before the calibration, the
magnetic units, the stress realization and the displacement. Its range
in lattice units diverges while its range in physical units vanishes.
The moving and contact limits follow from `Matches.tendsto` and
`Matches.tendsto_smeared` with this very weight. -/
theorem exists_tight_realization (ν : CriticalState) :
    ∃ (r : ℝ → ℕ) (W : Weight), IsLocalWeight r W ∧
      Tendsto r (𝓝[>] (0 : ℝ)) atTop ∧
      (∀ a x, (∫ σ, W a σ x ∂ν.val.toMeasure) = 1) ∧
      (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x, ν.val.toMeasure.real {σ | W a σ x ≠ 0} ≤ a ^ 4) ∧
      ∀ ℓ : ℝ × ℝ, Matches ν ℓ r W ∧ Vanishes ν ℓ W ∧
        (∀ H : Point 2 → Tensor, HasCompactSupport H →
          TendstoInMeasure ν.val.toMeasure (tested ℓ W H) (𝓝[>] (0 : ℝ)) 0 ∧
          Tendsto (fun a => ν.val.toMeasure.real {σ | tested ℓ W H a σ = 0})
            (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
        (∀ H : Point 2 → Tensor, IsTensorTest H →
          IsTightMeasureSet (Set.range fun a : Set.Ioi (0 : ℝ) =>
            Measure.map (tested ℓ W H a.val) ν.val.toMeasure)) ∧
        ∀ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ),
          IsMagneticCFTLimit ν z μ R Δ →
          ∀ (T : StressInsertion) (C : ℝ), IsStressEnergyTensor ν z μ Δ ℓ T C →
          ∀ v : Fin 3 → RealTest, IsCompactFamily v → v ≠ 0 →
            Tendsto (fun a => ∫ σ, |tested ℓ W (strain v) a σ| *
              Real.log (1 + |tested ℓ W (strain v) a σ|) ∂ν.val.toMeasure)
              (𝓝[>] (0 : ℝ)) atTop ∧
            ∀ q : ℝ≥0∞, 1 < q →
              Tendsto (fun a => lpNorm (tested ℓ W (strain v) a) q ν.val.toMeasure)
                (𝓝[>] (0 : ℝ)) atTop := by
  obtain ⟨r, W, hW, hm, hs, hall⟩ := Probability.Sparse.exists_sparse_template ν
  refine ⟨r, W, hW, IsLocalWeight.range_diverges hW hm hs, hm, hs, fun ℓ => ?_⟩
  obtain ⟨hx, hv⟩ := hall ℓ
  refine ⟨hx, hv, fun H hH => ⟨Vanishes.tendstoInMeasure hv H hH,
    Vanishes.probability_zero hv hW H hH⟩, tight_all ν ℓ hW hm hv, ?_⟩
  intro z μ R Δ hmag T C hT v hc hn
  exact ⟨Matches.strain_entropy hx hW hmag hT hc hn,
    fun _ hq => Matches.strain_norm hx hW hmag hT hc hn hq⟩

end StressTensor.IsingIII.Score.Sparse
end
