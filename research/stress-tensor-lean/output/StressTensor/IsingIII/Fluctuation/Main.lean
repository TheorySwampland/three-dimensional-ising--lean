module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Definition
public import Mathlib.MeasureTheory.Measure.Tight
import StressTensor.IsingIII.Fluctuation.Scale
import StressTensor.IsingIII.Fluctuation.Escape

/-! Fluctuations of the original lattice stress under the critical spin law.
All bounds use the given lattice calibration. Any deterministic translate
escapes compact sets as the mesh vanishes. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance

open QFTInfra.Foundation MeasureTheory Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

/-- A shear forces the reciprocal-volume lower bound and a uniform
small-interval estimate for the very same stress sum. -/
theorem stress_anti_concentration (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (H : Point 2 → Tensor) (hH : IsTensorTest H) (hs : HasShear H) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c / a ^ 3 ≤ (∫ σ, (stressSum ℓ H a σ) ^ 2 ∂ν.val.toMeasure) ∧
      ∀ b L : ℝ, 0 ≤ L →
        ν.val.toMeasure.real {σ | |stressSum ℓ H a σ - b| ≤ L} ≤
          M * (1 + L) * a ^ (3 / 2 : ℝ) := by
  -- The finite-volume argument works before passing to continuum fields.
  have _ := h
  have _ := hC
  have _ := hT
  exact StressTensor.IsingIII.Fluctuation.lattice_fluctuation ν ℓ hD hF H hH hs

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance

namespace StressTensor.IsingIII.Fluctuation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable (ν : CriticalState) (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2)
  (H : Point 2 → Tensor) (hH : IsTensorTest H) (hs : HasShear H)

include hD hF hH hs

private theorem stress_windows :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ b L : ℝ, 0 ≤ L →
      ν.val.toMeasure.real {σ | |stressSum ℓ H a σ - b| ≤ L} ≤
        M * (1 + L) * a ^ (3 / 2 : ℝ) := by
  obtain ⟨_, M, _, hM, h⟩ := lattice_fluctuation ν ℓ hD hF H hH hs
  exact ⟨M, hM, h.mono fun _ ha => ha.2⟩

/-- Every deterministic translate loses all probability in each fixed compact set. -/
theorem stress_escape_compact (b : ℝ → ℝ) (K : Set ℝ) (hK : IsCompact K) :
    Tendsto (fun a => ν.val.toMeasure.real {σ | stressSum ℓ H a σ - b a ∈ K})
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  escape_compact ν (stressSum ℓ H) (stress_windows ν ℓ hD hF H hH hs) b K hK

/-- In particular, the recentered laws are not tight along any vanishing mesh. -/
theorem stress_translates_not_tight (b : ℝ → ℝ) {ι : Type*} {l : Filter ι} [l.NeBot]
    (a : ι → ℝ) (ha : Tendsto a l (𝓝[>] (0 : ℝ))) :
    ¬ IsTightMeasureSet (Set.range fun i =>
      Measure.map (fun σ => stressSum ℓ H (a i) σ - b (a i)) ν.val.toMeasure) :=
  not_tight_translates ν (stressSum ℓ H) (fun _ ha' =>
    StressTensor.IsingIII.Covariance.measurable_stressSum ℓ ha' hH)
    (stress_windows ν ℓ hD hF H hH hs) b a ha

end StressTensor.IsingIII.Fluctuation
