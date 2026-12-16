module

public import UniqueCFT.Conformal.ObservationBoundDensityLogs
public import UniqueCFT.Observation.Entropy.ExtensionMask

/-! Only the three global and five local parameter labels need actual
spin likelihoods. Their pairwise estimates produce a deformation family
on the full ball, preserving all prescribed observations pointwise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Tiling Tiling.MaskedLog

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}

theorem full_label_mem (s : Scale) (j : Fin 3) :
    timeParameter (signedStep s.h j) ∈ fullParameters (timeParameter s.h) := by
  classical
  fin_cases j <;> simp [fullParameters, signedStep, timeParameter]

theorem full_label_cases {a : Point 2} (ha : a ∈ fullParameters (timeParameter s.h)) :
    ∃ j : Fin 3, a = timeParameter (signedStep s.h j) := by
  classical
  simp only [fullParameters, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨0, by simp [signedStep, timeParameter]⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, by simp [signedStep, timeParameter]⟩

theorem chart_label_cases (c : G.CellIndex) {a : Point 2}
    (ha : a ∈ chartParameters G.N c (timeParameter s.h)) :
    ∃ j : Fin 5, a = G.chartWidth c • G.chartParameter c j := by
  classical
  simp only [chartParameters, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [chartParameter]⟩
  · exact ⟨1, (G.chartParameter_exact c).1.symm⟩
  · exact ⟨2, (G.chartParameter_exact c).2.symm⟩
  · exact ⟨3, (G.chartParameter_signed c).1.symm⟩
  · exact ⟨4, (G.chartParameter_signed c).2.symm⟩

namespace ChartBounds

variable (hg : G.ChartBounds) {J : Type} [Finite J]
    (F : SpatialFamily (volume : Measure (Point 2)) J)

/-- Measured on the fixed reference input of a mask. Chart parameters
are converted from physical units to the units of the local cell. -/
structure PairBounds (C : ℝ) : Prop where
  full : ∀ (S : Finset G.CellIndex) (j k : Fin 3),
    LimL2Bound atTop (hg.jointReport F).sampleMeasure
      (fun n x => let y := (hg.jointReport F).maskedInput n S 0 x
                  Real.log ((hg.jointReport F).density n j y) -
                  Real.log ((hg.jointReport F).density n k y))
      (C * s.N ^ 4 * s.L *
        QuantumFieldTheory.radius (timeParameter (signedStep s.h j) -
          timeParameter (signedStep s.h k)) ^ (1 - s.δ))
  chart : ∀ c : G.CellIndex, c.val ∉ frozen G.N G.M G.K →
    ∀ (S : Finset G.CellIndex) (j k : Fin 5),
    LimL2Bound atTop (hg.jointReport F).sampleMeasure
      (fun n x => let y := hg.localReadout F n c ((hg.jointReport F).maskedInput n S 0 x)
                  Real.log (hg.localDensity n c j y) - Real.log (hg.localDensity n c k y))
      (C * s.M ^ 5 *
        QuantumFieldTheory.radius (G.chartWidth c • G.chartParameter c j -
          G.chartWidth c • G.chartParameter c k) ^ (1 - s.δ))

variable {hg F} {C : ℝ}

theorem PairBounds.finiteEstimate (h : hg.PairBounds F C) :
    FiniteEstimate s atTop (hg.jointReport F).sampleMeasure (hg.logs F) (timeParameter s.h) C := by
  constructor
  · intro S a ha b hb
    obtain ⟨j, rfl⟩ := full_label_cases ha
    obtain ⟨k, rfl⟩ := full_label_cases hb
    simp only [hg.exactMaskModel F j S, hg.exactMaskModel F k S]
    exact h.full S j k
  · intro c hc S a ha b hb
    obtain ⟨j, rfl⟩ := chart_label_cases c ha
    obtain ⟨k, rfl⟩ := chart_label_cases c hb
    simp only [hg.logs_chart F _ c S j, hg.logs_chart F _ c S k]
    exact h.chart c hc S j k

/-- Extend the finite labels without changing any sampled likelihood.
The number 15 depends only on the number of chart labels. -/
theorem PairBounds.extend (h : hg.PairBounds F C) (hC : 0 ≤ C) (hδ : s.δ < 1) (c₀ : ℝ) :
    ∃ D' : (hg.jointReport F).Logs,
      (∀ n, Agreement (hg.logs F n) (D' n) (timeParameter s.h)) ∧
      (hg.jointReport F).ExactMaskModel D' ∧
      MaskedLog.Deformation s atTop (hg.jointReport F).sampleMeasure D' (15 * C) c₀ := by
  obtain ⟨D', he, hd⟩ := h.finiteEstimate.extend hC hδ c₀
  refine ⟨D', he, ?_, hd⟩
  intro j S n
  rw [← (he n).full _ _ (full_label_mem s j)]
  exact hg.exactMaskModel F j S n

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
