module

public import UniqueCFT.Entropy.Cocycle.Closed
public import UniqueCFT.Entropy.Phase.Finite
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conversion to ordinary modular time and the explicit finite cocycle
estimate for the four nested matrix factors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open MeasureTheory Set PulseWord PulseWord.Algebra
open scoped ENNReal Real

theorem time_change (g : ℝ → ℝ≥0∞) :
    (∫⁻ s, weight s * g s) =
      ∫⁻ t, ENNReal.ofReal (π / (2 * Real.sinh (π * t) ^ 2)) * g (2 * π * t) := by
  have hp : 0 < 2 * π := by positivity
  have hr : (fun t : ℝ => 2 * π * t) '' univ = univ := by
    rw [image_univ, range_eq_univ]
    exact fun s => ⟨s / (2 * π), mul_div_cancel₀ _ hp.ne'⟩
  have hd (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (fun x => 2 * π * x) (2 * π) univ t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 * π)).hasDerivWithinAt (s := univ)
  have h := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ hd
    (fun _ _ _ _ ht => mul_le_mul_of_nonneg_left ht hp.le) (fun s => weight s * g s)
  rw [hr, setLIntegral_univ, setLIntegral_univ] at h
  refine h.trans (lintegral_congr fun t => ?_)
  simp only [weight_eq, show 2 * π * t / 2 = π * t by ring]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le]
  congr 2
  ring

variable {H ι κ τ β : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B P : VonNeumannAlgebra H} {Ω : H}
    [Fintype ι] [Fintype κ] [Fintype τ] [Fintype β]
    {R : Spectrum A ι} {T : Spectrum (join A B) τ}
    {L : Spectrum P κ} {Q : Spectrum (join P B) β}

/-- For a nested triple of finite factors, the weighted distance of
the two cocycles is at most the conditional mutual information. -/
theorem finite_time (hΩ : ‖Ω‖ = 1) (hp : P ≤ A) (ha : Factor A) (hb : Factor B)
    (hf : Factor P) (hab : Apart A B) (hr : R.Diagonal Ω) (ht : T.Diagonal Ω)
    (hl : L.Diagonal Ω) (hq : Q.Diagonal Ω) :
    (∫⁻ t, ENNReal.ofReal (π / (2 * Real.sinh (π * t) ^ 2)) * ENNReal.ofReal
      (dist (R.ratio T Ω (2 * π * t)) (L.ratio Q Ω (2 * π * t))) ^ 2) ≤
      ENNReal.ofReal (mutualInfo Ω A B - mutualInfo Ω P B) := by
  have h := Spectrum.weighted hΩ hp ha hb hf hab hr ht hl hq
  rwa [time_change (fun s => ENNReal.ofReal (dist (R.ratio T Ω s) (L.ratio Q Ω s)) ^ 2)] at h

end UniqueCFT.Entropy.Cocycle
end
