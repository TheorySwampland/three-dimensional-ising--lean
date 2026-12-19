module

public import StressTensor.IsingIII.Collision.Expansion.Form
public import StressTensor.IsingIII.Collision.Expansion.Contraction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A nonzero leading coefficient forces a nonzero four-point charge
in every sufficiently small rescaling of a fixed neighborhood. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Expansion

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Filter MeasureTheory
open scoped Topology ContDiff

variable {m : ℕ} {φ f : Space → ℝ} {F : ℝ → Space → ℝ} {U : Set Space}

/-- Only the kernels themselves need converge uniformly on the test
support. All m derivatives are passed to the fixed test. -/
theorem weak_limit (ho : Odd m) (hm : 2 ≤ m)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ f x)
    (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ (F t) x)
    (hu : TendstoUniformlyOn F f (𝓝[>] 0) (tsupport φ)) :
    Tendsto (fun t => (∫ x, φ x • charge m t (F t) x) / (t : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * ∫ x, φ x • leading m f x)) := by
  have hl := tendsto_total ho hm (L := form m φ f) (F := fun t => form m φ (F t))
    (fun v => tendsto_form v hφ hc hf hF hu)
  rw [integral_form _ hφ hc hf] at hl
  simp only [first_derivative] at hl
  refine hl.congr' ?_
  filter_upwards [hF] with t ht
  rw [integral_form _ hφ hc ht]
  simp only [total_derivative]

/-- A nonzero value in an open set is detected by a smooth, compactly
supported real test in that set. -/
theorem detects {g : Space → ℂ} {y : Space} (hu : IsOpen U) (hy : y ∈ U)
    (hg : ContinuousOn g U) (hne : g y ≠ 0) :
    ∃ φ : Space → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      (∫ x, φ x • g x) ≠ 0 := by
  by_contra! hz
  have he : g =ᵐ[volume.restrict U] (fun _ => 0) :=
    (ae_restrict_iff' hu.measurableSet).mpr
      (hu.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hg.locallyIntegrableOn hu.measurableSet) hz)
  exact hne (Measure.eqOn_open_of_ae_eq he hu hg continuousOn_const hy)

/-- The same open set detects the charge at all sufficiently small
positive scales, though the point may vary with the scale. -/
theorem eventually_nonzero (ho : Odd m) (hm : 2 ≤ m)
    (hu : IsOpen U) {y : Space} (hy : y ∈ U) (hne : leading m f y ≠ 0)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ U, ContDiffAt ℝ ∞ (F t) x)
    (hlim : ∀ S : Set Space, IsCompact S → S ⊆ U → TendstoUniformlyOn F f (𝓝[>] 0) S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x ∈ U, charge m t (F t) x ≠ 0 := by
  have hg : ContinuousOn (leading m f) U := by
    have hl : leading m f = first m ∘ iteratedFDeriv ℝ m f := funext fun x =>
      (first_derivative m f x).symm
    rw [hl]
    exact (first m).continuous.comp_continuousOn fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨φ, hφ, hc, hs, htest⟩ := detects hu hy hg hne
  have hl := weak_limit ho hm hφ hc (fun x hx => hf x (hs hx))
    (hF.mono fun _ ht x hx => ht x (hs hx)) (hlim _ hc.isCompact hs)
  filter_upwards [hl.eventually_ne (mul_ne_zero two_ne_zero htest)] with t ht
  by_contra! hz
  have he (x : Space) : φ x • charge m t (F t) x = 0 := by
    by_cases hx : x ∈ tsupport φ
    · rw [hz x (hs hx), smul_zero]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  exact ht (by simp only [he, integral_zero, zero_div])

end StressTensor.IsingIII.Collision.Expansion
end
