module

public import UniqueCFT.Lattice.Observation.Grid
public import UniqueCFT.Lattice.Overlap.Window
import Mathlib.Tactic.Ring

/-!
Uniform finite-domain estimates for orthogonal readouts in a small lattice
window. The ambient free domain need not be comparable to the window. The
same dose criterion applies to the original and the locally truncated readout.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Real IsingI
open scoped Classical RealInnerProductSpace

variable {D : Finset Site} {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Gaussian Overlap

variable {ν : CriticalState} {s ε p : ℝ} {r : ι → ↥D} {v : ι → E}

/-- Total dose and weighted squared-correlation rows at one lattice scale. -/
structure WindowBound (ν : CriticalState) (s ε : ℝ) (r : ι → ↥D) (v : ι → E) : Prop where
  total : (∑ j, ‖v j‖ ^ 2) * axialCorrelation ν ⌊s⌋₊ ≤ ε
  row : ∀ i, (∑ j, ‖v j‖ ^ 2 * spinCorrelation ν ((r j).val - (r i).val) ^ 2)
    ≤ ε * axialCorrelation ν ⌊s⌋₊

/-- Small enough local dose, with the bound uniform in all domain sizes. -/
theorem window_bound_of_dose (ν : CriticalState) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, 1 ≤ s →
      ∀ {D : Finset Site} {ι : Type*} [Fintype ι] (r : ι → ↥D), Function.Injective r →
        (∀ i j, (latticeRadius ((r j).val - (r i).val) : ℝ) ≤ L * s) →
        ∀ {F : Type*} [NormedAddCommGroup F] (v : ι → F), (∀ i, ‖v i‖ ^ 2 ≤ d / varianceScale ν s) →
          WindowBound ν s ε r v := by
  obtain ⟨A, hA, h⟩ := weighted_rows ν L hL
  refine ⟨ε / A, div_pos hε hA, ?_⟩
  intro s hs T κ _ x hx hdiam F _ w hw
  have hb := h s _ hs (div_pos hε hA).le (fun i => (x i).val)
    (Subtype.val_injective.comp hx) hdiam (fun i => ‖w i‖ ^ 2) hw
  rw [mul_div_cancel₀ _ hA.ne'] at hb
  exact ⟨hb.1, hb.2⟩

/-- Small enough window fraction with a fixed upper bound on the nominal dose. -/
theorem window_bound_of_relative (ν : CriticalState) {C L ε : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ s ℓ : ℝ, 1 ≤ s → s ≤ θ * ℓ →
      ∀ {D : Finset Site} {ι : Type*} [Fintype ι] (r : ι → ↥D), Function.Injective r →
        (∀ i j, (latticeRadius ((r j).val - (r i).val) : ℝ) ≤ L * s) →
        ∀ {F : Type*} [NormedAddCommGroup F] (v : ι → F), (∀ i, ‖v i‖ ^ 2 ≤ C / varianceScale ν ℓ) →
          WindowBound ν s ε r v := by
  obtain ⟨θ, hθ, h⟩ := small_window_rows ν C L ε hC hL hε
  refine ⟨θ, hθ, ?_⟩
  intro s ℓ hs hℓ T κ _ x hx hdiam F _ w hw
  have hb := h s ℓ hs hℓ (fun i => (x i).val) (Subtype.val_injective.comp hx)
    hdiam (fun i => ‖w i‖ ^ 2) (fun _ => sq_nonneg _) hw
  exact ⟨hb.1, hb.2⟩

omit [InnerProductSpace ℝ E] in
theorem WindowBound.weighted_row {T : Finset Site} {κ F : Type*} [Fintype κ]
    [NormedAddCommGroup F] {t : κ → ↥T} {w : κ → F}
    (h : WindowBound ν s ε r v) (ht : WindowBound ν s ε t w) (hε : ε ≤ 1) (k : κ) :
    (∑ i, ‖v i‖ ^ 2) * (∑ j, ‖w j‖ ^ 2 * spinCorrelation ν ((t j).val - (t k).val) ^ 2)
      ≤ ε := by
  have hr := (ht.row k).trans (mul_le_of_le_one_left (axial_pos ν s).le hε)
  exact (mul_le_mul_of_nonneg_left hr (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h.total

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform positive and negative moments under pure noise. -/
theorem WindowBound.moments (h : WindowBound ν s ε r v) (hv : Signal.Orthogonal v)
    (hp : 1 ≤ p) (hε : ε ≤ 1) (hsmall : ε ≤ gradientThreshold p) :
    RpowBound (stdGaussian E) (Mixture.density (gridPrior D) (Signal.linear v (spin r)))
      p (√2) ∧
    RpowBound (stdGaussian E) (Mixture.density (gridPrior D) (Signal.linear v (spin r)))
      (-p) (√2) :=
  grid_moments ν r hv hp (fun i => (h.weighted_row h hε i).trans hsmall)

/-- A different free box can be used for the truncation at each measured
site. The exponential parameter accounts for the subsequent change of law
and approximation of the magnetization. -/
theorem WindowBound.truncated {T : Finset Site} {κ F : Type*} [Fintype κ]
    [NormedAddCommGroup F] {t : κ → ↥T} {w : κ → F}
    (h : WindowBound ν s ε t w) (ht : WindowBound ν s ε r v)
    (hv : Signal.Orthogonal v) (hp : 1 ≤ p)
    (hε : ε ≤ 1) (hsmall : 4 * ε ≤ gradientThreshold p) (i : ι) :
    SquareExpBound (stdGaussian E)
      (Mixture.mean (gridPrior D) (Signal.linear v (spin r)) (spin r i))
      (4 * squareScale p (fun j => ‖w j‖ ^ 2)) (√2) := by
  have hs := (mul_le_mul_of_nonneg_left (h.weighted_row ht hε i)
    (by norm_num : (0 : ℝ) ≤ 4)).trans hsmall
  rw [mul_left_comm] at hs
  have hu := squareScale_small (w := fun j => ‖w j‖ ^ 2) hp hs
  have hn := squareScale_nonneg p (w := fun j => ‖w j‖ ^ 2) (fun _ => sq_nonneg _)
  refine grid_squareExpBound ν r hv (r i) (mul_nonneg (by norm_num) hn) ?_
  linear_combination hu

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The squared truncation error is proportional to the axial correlation.
Its contribution to the exponential constant stays uniform. -/
theorem WindowBound.error (h : WindowBound ν s ε r v) (p : ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hε : ε ≤ 1) :
    2 * squareScale p (fun j => ‖v j‖ ^ 2) * (A * axialCorrelation ν ⌊s⌋₊) ≤
      π ^ 2 / 4 * p ^ 2 * A := by
  have hn : 0 ≤ π ^ 2 / 4 * p ^ 2 * A := by positivity
  unfold squareScale
  exact (show _ = π ^ 2 / 4 * p ^ 2 * A *
    ((∑ j, ‖v j‖ ^ 2) * axialCorrelation ν ⌊s⌋₊) by ring).trans_le
      (mul_le_of_le_one_right hn (h.total.trans hε))

end UniqueCFT.Observation.Gibbs
end
