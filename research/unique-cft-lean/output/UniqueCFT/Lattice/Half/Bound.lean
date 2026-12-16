module

public import UniqueCFT.Lattice.Half.Upper
public import UniqueCFT.Entropy.Half.Average
public import UniqueCFT.Lattice.Loop.ForceRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Half-disk root bound in the critical Ising plane. The bound has
one logarithm times the reciprocal area. Small radii are covered by
the single-site entropy estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Half Entropy.Sweep QFTModel.Ising3D Real

private theorem half_bound {S : Finset Sweep.Site → ℝ} {M K : ℝ}
    (hs : Submodular S) (ht : TranslationInvariant S) (hb : SiteBound S M)
    (he : ExteriorDecay S) (hk : 0 ≤ K)
    (hu : ∀ L : ℝ, 0 < L → ∀ ω : Circle × ℂ, sampleGain S L ω ≤ K * (1 + log (2 + L))) :
    Step.HalfBound S (4 * M + 102400 * K) := by
  intro x hx
  have hm := (abs_nonneg _).trans (hb 0 ∅)
  have hp : 1 ≤ 1 + log (2 + x) := le_add_of_nonneg_right (log_nonneg (by linarith))
  have hc : 0 < (1 + x) ^ 2 := by positivity
  rw [le_div_iff₀ hc]
  rcases le_total x 1 with h | h
  · have h₁ := (le_abs_self _).trans (TwoSided.pressure_bound hb (Step.halfDisk x) 0)
    have h₂ : (1 + x) ^ 2 ≤ 4 := by nlinarith
    apply (mul_le_mul_of_nonneg_right h₁ hc.le).trans
    exact (mul_le_mul_of_nonneg_left h₂ hm).trans
      ((show M * 4 ≤ 4 * M + 102400 * K by linarith only [hk]).trans
        (le_mul_of_one_le_right (by positivity) hp))
  have hl : 0 < x / 20 := by positivity
  have hf := half_estimate hs ht hb he hl (hu _ hl)
  rw [show 20 * (x / 20) = x by ring] at hf
  have hg : TwoSided.pressure S (Step.halfDisk x) 0 * x ^ 2 ≤
      25600 * K * (1 + log (2 + x)) := by
    have hlog := log_le_log (by positivity : 0 < 2 + x / 20)
      (show 2 + x / 20 ≤ 2 + x by linarith)
    linarith only [hf, mul_le_mul_of_nonneg_left hlog hk]
  have hu' : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have ha : 0 ≤ 1 + log (2 + x) := zero_le_one.trans hp
  rcases le_total (TwoSided.pressure S (Step.halfDisk x) 0) 0 with hq | hq
  · exact (mul_nonpos_of_nonpos_of_nonneg hq hc.le).trans (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left hu' hq, hg, mul_nonneg hm ha]

/-- Simultaneous bound for all positive half-disk radii. -/
theorem planeHalfBound (ν : CriticalState) :
    ∃ K, 0 ≤ K ∧ Step.HalfBound (planeEntropy ν) K := by
  obtain ⟨C,hC,h⟩ := planeHalfGain ν
  have hm := (abs_nonneg _).trans (planeEntropy_siteBound ν 0 ∅)
  refine ⟨4 * log 2 + 102400 * C, ?_,
    half_bound (planeEntropy_submodular ν) (planeEntropy_translation ν)
      (planeEntropy_siteBound ν) (planeExteriorDecay ν) hC h⟩
  positivity

end UniqueCFT
end
