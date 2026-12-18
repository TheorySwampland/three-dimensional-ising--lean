module

public import StressTensor.Local.Frequency
public import StressTensor.Local.Cosine
public import StressTensor.Local.Embedding.Mask
public import StressTensor.Local.Remote.Polynomial
public import StressTensor.Local.Remote.Schedule

/-! Fixed relative width and finite physical cutoff. Exterior magnetic
legs may coincide with each other. Only the detector cube must avoid
their supports. No differentiated correlation kernel is postulated. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Affine (signal prior strength velocity direction)
open StressTensor.Affine.Rotated (Labels)
open Grid (Box siteLift StableAlong)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ} {M L m : ℕ} {s : ℕ → ℕ} {R : ℕ → ℝ}
    {x : ℕ → Site} {y : Point 2} {A : Tensor} {γ : ℝ}

namespace Schedule

/-- Combine the interior mask with the entire exterior magnetic window. -/
theorem detector_limit (h : IsMagneticCFTLimit ν z μ W Δ)
    (hM : 0 < M) (hML : M ≤ L) (hs : Tendsto s atTop atTop)
    {I : ℕ → Finset Site} (hI : Grid.Stable I)
    (hc : TrueControl ν M A γ) (hg : PureControl ν M A γ)
    {w : Observable s L} (hw : Test s L w) :
    ∃ l : ℝ, Tendsto (fun n =>
      ∫ t, Affine.score ν (Box (s n) M) (strength ν (s n)) (velocity A 0) (fun _ => γ)
        (readProjection (embed (box_subset (s n) hML)) t) *
      (density (prior ν (Box (s n) L))
        (signal (Box (s n) L) (Remote.visible (Box (s n) M) (I (s n)) (strength ν (s n)))) t *
          w n t) ∂stdGaussian (Space s L n)) atTop (𝓝 l) := by
  obtain ⟨_,hm⟩ := along (hI.union ((Grid.stable_box L).sdiff (Grid.stable_box M))) hs
  obtain ⟨l,hl⟩ := fixed_limit h hM hML hs hc hg (masked_law h L hs hm) hw
  refine ⟨l,hl.congr fun n => ?_⟩
  rw [input_density]
  rfl

end Schedule

variable (h : IsMagneticCFTLimit ν z μ W Δ) (hM : 0 < M) (hML : M < L)
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y))

include h hM hML hR hs hratio hδ hx

/-- The full magnetic product at any fixed finite order. -/
theorem magnetic_limit {f : Fin m → RealTest}
    (hf : ∀ i, tsupport (f i : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L})
    (A : Tensor) (S : Finset (Labels M)) :
    ∃ l : ℝ, Tendsto (fun n => ∫ σ, Embedding.score ν A M (s n) S σ *
      Unit.magnetic z f (R n) (fun i => σ (i - x n)) ∂ν.val.toMeasure) atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := Schedule.detector_limit h hM hML.le hs (Embedding.mask_stable M S)
    (true_control ν hM A) (pure_control ν hM A)
    (Remote.sensor_test h hR hs hratio hδ hx hML hf)
  refine ⟨l,hl.congr' ?_⟩
  filter_upwards [Remote.magnetic_report ν z hR hs hratio hδ hx hML hf] with n hn
  exact (hn (velocity A 0) 0 (Embedding.mask M S (s n))).symm

/-- The exterior cosine modes determine the spin-even local reading. -/
theorem cosine_limit {f : RealTest}
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L})
    (A : Tensor) (S : Finset (Labels M)) :
    ∃ l : ℝ, Tendsto (fun n => ∫ σ, Embedding.score ν A M (s n) S σ *
      Real.cos ((z (R n)⁻¹ : ℝ) * rawMagnetization (R n)⁻¹ (fun i => σ (i - x n)) f)
        ∂ν.val.toMeasure) atTop (𝓝 l) := by
  obtain ⟨_,ht⟩ := Remote.tendsto_sensor h hR hs hratio hδ hx hML hf
  obtain ⟨l,hl⟩ := Schedule.detector_limit h hM hML.le hs (Embedding.mask_stable M S)
    (true_control ν hM A) (pure_control ν hM A) (Schedule.cosine_test ht)
  refine ⟨l,hl.congr' ?_⟩
  filter_upwards [Remote.sensor_vanishes ν z hR hs hratio hδ hx hML hf,
    Remote.sensor_reads ν z hR hs hratio hδ hx hML hf] with n hv hr
  have he := Remote.cosine_report ν (strength ν (s n)) (velocity A 0) 0
    (Embedding.mask M S (s n)) (box_subset (s n) hML.le) hv
  simp only [hr] at he
  exact he.symm

end StressTensor.Local
end
