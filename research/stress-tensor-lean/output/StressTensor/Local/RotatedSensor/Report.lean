module

public import StressTensor.Local.RotatedSensor.Main
public import StressTensor.Local.Remote.Report
public import StressTensor.Local.Rotated.Mask
public import StressTensor.Local.Schedule

/-! Read the rotated experiment against the actual masked density on
the padded detector.  The model on the inner cube is unchanged and
every magnetic leg outside the padded detector vanishes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedSensor

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (householder_orthogonal)
open UniqueCFT.Observation
open StressTensor.Affine (Space rawSignal strength meanScore velocity)
open StressTensor.Affine.Rotated (Labels)
open scoped Topology RealInnerProductSpace

variable {D T : Finset Site} {M L : ℕ}

theorem restricted_score (ν : CriticalState) (s : ℕ) (hDT : D ⊆ T)
    (v : Site → Point 2) (γ : Site → ℝ) :
    Affine.score ν D (Grid.weight ν s T) v γ = Affine.score ν D (strength ν s) v γ := by
  have hs : Affine.signal D (Grid.weight ν s T) = Affine.signal D (strength ν s) := by
    funext ω
    ext i
    simp only [Affine.signal, UniqueCFT.Transfer.record, rawSignal, WithLp.ofLp_toLp,
      Grid.weight, ite_eq_left (hDT i.property),strength]
  have hd : Affine.direction D (Grid.weight ν s T) v γ =
      Affine.direction D (strength ν s) v γ := by
    funext ω
    ext i
    simp only [Affine.direction, UniqueCFT.Transfer.record, Affine.rawDirection,
      WithLp.ofLp_toLp,Grid.weight,ite_eq_left (hDT i.property),strength]
  rw [Affine.score,hs,hd]
  rfl

theorem restricted_mean (ν : CriticalState) (s : ℕ) (hDT : D ⊆ T)
    (v : Site → Point 2) (γ : Site → ℝ) (P : Finset ↥D) :
    meanScore ν D (Grid.weight ν s T) v γ P = meanScore ν D (strength ν s) v γ P := by
  have he (σ : SpinConfiguration) :
      rawSignal D (Grid.weight ν s T) σ = rawSignal D (strength ν s) σ := by
    ext i
    simp only [rawSignal,WithLp.ofLp_toLp,Grid.weight,ite_eq_left (hDT i.property),strength]
  funext σ
  rw [meanScore,meanScore,restricted_score ν s hDT,he]

theorem visible_weight (ν : CriticalState) (u : Point 2) (s : ℕ)
    (S : Finset (Labels M)) (hML : 2*M < L) :
    Remote.visible (Rotated.inner u M s) (Rotated.mark u M S s)
      (Grid.weight ν s (Rotated.outer u L s)) =
      Grid.weight ν s (Rotated.actual u M L S s) := by
  funext i
  by_cases hi : i ∈ Rotated.mark u M S s
  · have ho := Rotated.inner_outer u s hML (Rotated.mark_subset u s S hi)
    simp [Remote.visible,Grid.weight,Rotated.actual,hi,ho]
  by_cases ho : i ∈ Rotated.outer u L s <;>
    simp [Remote.visible,Grid.weight,Rotated.actual,hi,ho]

theorem cosine_report (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (u : Point 2) (A : Tensor) (S : Finset (Labels M))
    {R : ℕ → ℝ} {s : ℕ → ℕ} {x : ℕ → Site} {δ : ℝ} {y : Point 2} {f : RealTest}
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y))
    (hML : 2*M < L)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*((2*M:ℕ):ℝ) < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    ∀ᶠ n in atTop,
    (∫ σ, meanScore ν (Rotated.inner u M (s n)) (strength ν (s n)) (velocity A 0) 0
        (Ward.mask (Rotated.inner u M (s n)) (Rotated.mark u M S (s n))) σ *
      Real.cos ((z (R n)⁻¹ : ℝ) * rawMagnetization (R n)⁻¹ (fun i => σ (i-x n)) f)
      ∂ν.val.toMeasure) =
    ∫ t, Affine.score ν (Rotated.inner u M (s n)) (strength ν (s n)) (velocity A 0) 0
        (readProjection (embed (Rotated.padding u (s n) hML)) t) *
      (Schedule.masked s (4*L) ν (Rotated.actual u M L S ∘ s) n t *
        Remote.cosine (Remote.sensor ν z f (R n) (x n) (s n) (4*L)) t)
      ∂stdGaussian (Space (Grid.Box (s n) (4*L))) := by
  filter_upwards [vanishes ν z hR hs hratio hδ hx hML hf,
    reads ν z (householder_orthogonal u) hR hs hratio hδ hx hML hf] with n hn hr
  have he := Remote.cosine_report ν (Grid.weight ν (s n) (Rotated.outer u L (s n)))
    (velocity A 0) 0 (Rotated.mark u M S (s n)) (Rotated.padding u (s n) hML)
    (v := Remote.sensor ν z f (R n) (x n) (s n) (4*L))
    (fun i hi => hn i (Rotated.inner_subset u (s n) M hi))
  rw [restricted_mean ν _ (Rotated.inner_outer u (s n) hML),
    restricted_score ν _ (Rotated.inner_outer u (s n) hML), visible_weight ν _ _ _ hML] at he
  simp only [Rotated.outer,hr] at he
  exact he

end StressTensor.Local.RotatedSensor
end
