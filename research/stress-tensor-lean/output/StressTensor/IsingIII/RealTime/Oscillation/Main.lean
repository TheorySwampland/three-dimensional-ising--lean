module

public import StressTensor.IsingIII.RealTime.Oscillation.Amplitude
public import StressTensor.IsingIII.RealTime.Band.Oscillation
public import StressTensor.IsingIII.RealTime.Schur.Weight
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Time averaging of two physical unit energy bands. The gap is their
difference in angular frequency, including the diagonal. The estimate
uses only the norm of the bounded cut of the point form. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Oscillation

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
open UniqueCFT.GNS.Spectrum
open scoped ComplexConjugate SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {u : ℝ → ℂ} {B : ℝ → ℝ}

theorem phase_cancel (i l : ℕ) (t : ℝ) :
    wave ((i : ℝ) - l) t * (conj (Complex.exp (Complex.I * (i : ℂ) * (t : ℂ))) *
      Complex.exp (Complex.I * (l : ℂ) * (t : ℂ))) = 1 := by
  rw [wave, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, map_mul,
    map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  convert Complex.exp_zero using 2
  ring

theorem phase_split (U : OneParameterUnitaryGroup E) (i l : ℕ) (A : E →L[ℂ] E)
    (x y : E) (u : ℝ → ℂ) (t : ℝ) :
    u t * ⟪U.U (-t) (Band.proj U i x), A (U.U (-t) (Band.proj U l y))⟫_ℂ =
      wave ((i : ℝ) - l) t * amplitude A u (Band.V U i x) (Band.V U l y) t := by
  rw [amplitude, Band.V, Band.V, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc (conj _), mul_left_comm (wave _ _) (u t), ← mul_assoc (wave _ _),
    phase_cancel, one_mul]

theorem block_integrable (U : OneParameterUnitaryGroup E) (i l : ℕ) (A : E →L[ℂ] E)
    (x y : E) (hu : Integrable u) :
    Integrable (fun t => u t *
      ⟪U.U (-t) (Band.proj U i x), A (U.U (-t) (Band.proj U l y))⟫_ℂ) := by
  have hv := (U.continuous (Band.proj U i x)).comp continuous_neg
  have hw := A.continuous.comp ((U.continuous (Band.proj U l y)).comp continuous_neg)
  refine (hu.norm.mul_const (‖Band.proj U i x‖ * (‖A‖ * ‖Band.proj U l y‖))).mono'
    (hu.1.mul (hv.inner hw).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  rw [norm_group, ← norm_group U (-t) (Band.proj U l y)]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)

/-- No input decay away from the diagonal is required. -/
theorem block_bound (hU : PositiveSpectrum U) (i l N : ℕ) (A : E →L[ℂ] E)
    (x y : E) (hu : ContDiff ℝ ∞ u) (hi : Integrable B)
    (hb : ∀ k ≤ N, ∀ t, ‖iteratedDeriv k u t‖ ≤ B t) :
    ‖∫ t, u t * ⟪U.U (-t) (Band.proj U i x), A (U.U (-t) (Band.proj U l y))⟫_ℂ‖ ≤
      6 ^ N * (∫ t, B t) * ‖A‖ / Schur.gap i l ^ N * ‖Band.proj U i x‖ * ‖Band.proj U l y‖ := by
  simp_rw [phase_split]
  exact amplitude_decay ((i : ℝ) - l) A hu (Band.smooth_V hU i x) (Band.smooth_V hU l y)
    (Band.norm_iteratedDeriv_V hU i x) (Band.norm_iteratedDeriv_V hU l y) hi hb

def timeSize (N : ℕ) (u : ℝ → ℂ) :=
  ∑ k ∈ Finset.range (N + 1), ∫ t, ‖iteratedDeriv k u t‖

theorem timeSize_nonneg (N : ℕ) (u : ℝ → ℂ) : 0 ≤ timeSize N u :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

theorem block_decay (hU : PositiveSpectrum U) (i l N : ℕ) (A : E →L[ℂ] E) (x y : E)
    (hu : ContDiff ℝ ∞ u) (hi : ∀ k ≤ N, Integrable (iteratedDeriv k u)) :
    ‖∫ t, u t * ⟪U.U (-t) (Band.proj U i x), A (U.U (-t) (Band.proj U l y))⟫_ℂ‖ ≤
      6 ^ N * timeSize N u * ‖A‖ / Schur.gap i l ^ N * ‖Band.proj U i x‖ *
        ‖Band.proj U l y‖ := by
  let F (k : ℕ) (t : ℝ) := ‖iteratedDeriv k u t‖
  have hf (k : ℕ) (hk : k ∈ Finset.range (N+1)) : Integrable (F k) :=
    (hi k (Finset.mem_range_succ_iff.mp hk)).norm
  have h := block_bound hU i l N A x y hu (integrable_finsetSum _ hf)
    (fun k hk t => Finset.single_le_sum (f := fun j => F j t)
      (fun j _ => norm_nonneg _) (Finset.mem_range_succ_iff.mpr hk))
  rw [integral_finsetSum _ hf] at h
  exact h

theorem compact_block (hU : PositiveSpectrum U) (i l N : ℕ) (A : E →L[ℂ] E) (x y : E)
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ‖∫ t, u t * ⟪U.U (-t) (Band.proj U i x), A (U.U (-t) (Band.proj U l y))⟫_ℂ‖ ≤
      6 ^ N * timeSize N u * ‖A‖ / Schur.gap i l ^ N * ‖Band.proj U i x‖ *
        ‖Band.proj U l y‖ :=
  block_decay hU i l N A x y hu (fun k _ => compact_integrable hu hc k)

theorem schwartz_integrable (f : 𝓢(ℝ, ℂ)) (k : ℕ) : Integrable (iteratedDeriv k f) := by
  rw [← integrable_norm_iff ((f.smooth ⊤).continuous_iteratedDeriv k (by simp)).aestronglyMeasurable]
  simpa only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    SchwartzMap.integrable_pow_mul_iteratedFDeriv volume f 0 k

theorem schwartz_decay (ξ : ℝ) (N : ℕ) (f : 𝓢(ℝ, ℂ)) :
    ‖∫ t, wave ξ t * f t‖ ≤
      2 ^ N * ((∫ t, ‖f t‖) + ∫ t, ‖iteratedDeriv N f t‖) / (1 + |ξ|) ^ N :=
  decay ξ (f.smooth ⊤) (fun k _ => schwartz_integrable f k)

theorem schwartz_block (hU : PositiveSpectrum U) (i l N : ℕ) (A : E →L[ℂ] E) (x y : E)
    (f : 𝓢(ℝ, ℂ)) :
    ‖∫ t, f t * ⟪U.U (-t) (Band.proj U i x), A (U.U (-t) (Band.proj U l y))⟫_ℂ‖ ≤
      6 ^ N * timeSize N f * ‖A‖ / Schur.gap i l ^ N * ‖Band.proj U i x‖ *
        ‖Band.proj U l y‖ :=
  block_decay hU i l N A x y (f.smooth ⊤) (fun k _ => schwartz_integrable f k)

end StressTensor.IsingIII.RealTime.Oscillation
end
