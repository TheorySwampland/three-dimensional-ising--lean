module

public import UniqueCFT.Lattice.Report.Restart.Outcome
public import UniqueCFT.Lattice.Report.Restart.Selector
import Mathlib.Tactic.Ring

/-! Actual same-slot reports at a common relative gain. Every
output coordinate is arbitrarily contracting, uniformly over
translations, previous slots and microscopic cell widths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Filter
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D ε α : ℝ} {W V : Allowed P s} {Y Z : Allowed P (s*n)} {hn : 0 < n}

def delta (W V : Allowed P s) (z : Site) (b : P.menu.A) (σ : SpinConfiguration) :=
  ((W.copies z).kernel σ).mass b - ((V.copies z).kernel σ).mass b

theorem delta_local (W V : Allowed P s) (z : Site) (b : P.menu.A) :
    SpinLocal ((W.copies z).sites ∪ (V.copies z).sites) (delta W V z b) :=
  fun σ τ he => congrArg₂ (· - ·)
    (((W.copies z).locality b).mono Finset.subset_union_left σ τ he)
    (((V.copies z).locality b).mono Finset.subset_union_right σ τ he)

theorem delta_shift (W V : Allowed P s) (z : Site) (b : P.menu.A) :
    shiftReading (s • z) (delta W V 0 b) = delta W V z b := by
  funext σ
  simp only [delta,shiftReading,Allowed.copies,Instrument.copies,Instrument.move,smul_zero,add_zero]

set_option maxHeartbeats 650000 in
theorem Tame.reference_square (h : Tame P) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}
      {hn : 0 < n} {D α : ℝ}, W.Follows Y hn (α * W.referenceGain n) →
      V.Follows Z hn (α * V.referenceGain n) → Y.slot = Z.slot → |α| ≤ 2 →
      Close W V D → 0 < D → ∀ z b,
      (∫ σ, (delta Y Z z b σ)^2 ∂ν.val.toMeasure) ≤ ε*D^2 := by
  filter_upwards [h.output_square he] with n hu
  intro s W V Y Z hn D α hy hz hi ha hD hd z b
  rw [← delta_shift]
  apply ((delta_local Y Z 0 b).square.integral_translate ν ((s*n) • z)).trans_le
  apply le_trans _ (hu Z.slot b hD hd ha)
  apply le_of_eq
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  change (delta Y Z 0 b σ)^2 = _
  rw [delta,follows_kernel hy,follows_kernel hz,hi]
  rfl

theorem Tame.reference_letter (h : Tame P) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}
      {hn : 0 < n} {D α : ℝ}, W.Follows Y hn (α * W.referenceGain n) →
      V.Follows Z hn (α * V.referenceGain n) → Y.slot = Z.slot → |α| ≤ 2 →
      Close W V D → 0 < D → LetterClose Y Z (ε*D) := by
  filter_upwards [h.reference_square (pow_pos he 2)] with n hu
  intro s W V Y Z hn D α hy hz hi ha hD hd z b
  exact Observation.integral_abs_le_of_sq ((delta_local Y Z z b).memLp_two ν.val)
    (mul_pos he hd).le ((hu hy hz hi ha hD hd z b).trans_eq (mul_pow _ _ _).symm)

theorem Tame.reference_output (h : Tame P) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : P.menu.I) (b : P.menu.A)
      {s : ℕ} {W V : Allowed P s} {D α : ℝ},
      Close W V D → 0 < D → |α| ≤ 2 →
      (∫ σ, |(W.output n i (α * W.referenceGain n) σ).mass b -
        (V.output n i (α * V.referenceGain n) σ).mass b| ∂ν.val.toMeasure) ≤ ε * D := by
  filter_upwards [h.output_square (pow_pos he 2)] with n hu
  intro i b s W V D α hD hd ha
  have hm (U : Allowed P s) :
      SpinLocal (Response.Block.entries U.copies n).sites
      (fun σ => (U.output n i (α * U.referenceGain n) σ).mass b) :=
    (Response.Block.entries U.copies n).mean_local _
  exact Observation.integral_abs_le_of_sq
    (((hm W).memLp_two ν.val).sub ((hm V).memLp_two ν.val)) (mul_pos he hd).le
    ((hu i b hD hd ha).trans_eq (mul_pow _ _ _).symm)

end UniqueCFT.Report.Restart
end
