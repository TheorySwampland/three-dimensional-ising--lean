module

public import NonzeroQFT.SpectralPacketFourierPhase
public import NonzeroQFT.SpectralPacketFourierPositive
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Positivity at fixed transverse momentum

Finite reflected Gram forms give a positive matrix at each transverse momentum
for continuous integrable matrix entries. Time arguments, polarizations and
orbit labels can all be included in the finite index. The Euclidean form uses
the angular frequency convention of equation (A7).
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexOrder

namespace NonzeroQFT

/-- Spatial Fourier localization for a finite positive matrix kernel in planar
coordinates. The hypothesis allows repeated labels at different locations. -/
theorem spectralPacket_fourier_positive {ι : Type} [Fintype ι]
    {K : ι → ι → (Fin 2 → ℝ) → ℂ}
    (hK : ∀ i j, Continuous (K i j)) (hI : ∀ i j, Integrable (K i j))
    (hGram : ∀ (κ : Type) [Fintype κ] (a : κ → ι) (x : κ → Fin 2 → ℝ) (u : κ → ℂ),
      0 ≤ ∑ r, ∑ t, star (u r) * u t * K (a r) (a t) (x t - x r))
    (c : ι → ℂ) (p : Fin 2 → ℝ) :
    0 ≤ ∑ i, ∑ j, star (c i) * c j * ∫ y, spectralPacketPhase p y * K i j y := by
  let F (i j : ι) (y : Fin 2 → ℝ) :=
    star (c i) * c j * (spectralPacketPhase p y * K i j y)
  have hc (i j : ι) : Continuous (F i j) :=
    continuous_const.mul ((continuous_spectralPacketPhase p).mul (hK i j))
  have hi (i j : ι) : Integrable (F i j) :=
    ((hI i j).bdd_mul (continuous_spectralPacketPhase p).aestronglyMeasurable
      (c := 1) (ae_of_all _ (fun y => (norm_spectralPacketPhase p y).le))).const_mul _
  have hr (i : ι) : Integrable (fun y => ∑ j, F i j y) :=
    integrable_finsetSum _ fun _ _ => hi _ _
  have h := spectralPacket_integral_nonneg_of_gram
    (F := fun y => ∑ i, ∑ j, F i j y)
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hc i j)
    (integrable_finsetSum _ fun i _ => hr i) (spectralPacket_phase_gram hGram c p)
  rw [integral_finsetSum _ (fun i _ => hr i)] at h
  simpa only [integral_finsetSum _ (fun j _ => hi _ j), F, integral_const_mul] using h

/-- In an orthonormal frame, localization gives a real nonnegative Fourier Gram
form at each physical momentum, with phase `exp (-i ⟪p,y⟫)`. -/
theorem spectralPacket_fourier_positive_euclidean {ι : Type} [Fintype ι]
    {K : ι → ι → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hK : ∀ i j, Continuous (K i j)) (hI : ∀ i j, Integrable (K i j))
    (hGram : ∀ (κ : Type) [Fintype κ] (a : κ → ι) (x : κ → EuclideanSpace ℝ (Fin 2))
      (u : κ → ℂ), 0 ≤ ∑ r, ∑ t, star (u r) * u t * K (a r) (a t) (x t - x r))
    (c : ι → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ∑ i, ∑ j, star (c i) * c j *
      ∫ y, Complex.exp ((-inner ℝ p y : ℝ) * Complex.I) * K i j y := by
  let e := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hm : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have hc : Continuous e := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.continuous
  have h := spectralPacket_fourier_positive (K := fun i j x => K i j (e x))
    (fun i j => (hK i j).comp hc)
    (fun i j => ((hm.integrable_comp (hI i j).aestronglyMeasurable).2 (hI i j)))
    (fun κ _ a x u => hGram κ a (fun k => e (x k)) u) c p.ofLp
  have he (i j : ι) : (∫ x, spectralPacketPhase p.ofLp x * K i j (e x)) =
      ∫ y, Complex.exp ((-inner ℝ p y : ℝ) * Complex.I) * K i j y := by
    rw [← hm.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [spectralPacketPhase, PiLp.inner_apply, e, mul_comm]
  simpa only [he] using h

end NonzeroQFT
