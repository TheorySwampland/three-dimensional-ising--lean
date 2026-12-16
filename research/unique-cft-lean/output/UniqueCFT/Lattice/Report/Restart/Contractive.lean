module

public import UniqueCFT.Lattice.Report.Restart.Tame
public import UniqueCFT.Lattice.Report.Radial.Map

/-! A common local contraction interface for actual magnetic gains.
Input control is needed only at the level of the mark and the
letter first moments. All output letters obey quadratic estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory QFTModel.Ising3D

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s : ℕ} {i : P.menu.I} {g : Radial.Gain P} {good : ℕ → Prop}

structure Contractive (P : Protocol ν p) (n : ℕ) (i : P.menu.I)
    (g : Radial.Gain P) (good : ℕ → Prop) : Prop where
  step : ∀ {s : ℕ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}
    {hn : 0 < n} {D : ℝ}, P.applicable (s*n) i → good (s*n) →
    W.Follows Y hn (g s W) → V.Follows Z hn (g s V) → Y.slot = i → Z.slot = i →
    Close W V D → LetterClose W V D → 0 < D →
    Close Y Z (D/2) ∧ ∀ z b, (∫ σ, (delta Y Z z b σ)^2 ∂ν.val.toMeasure) ≤ (D/2)^2

def Strong (W V : Allowed P s) (D : ℝ) : Prop :=
  Close W V D ∧ ∀ b, (∫ σ, (delta W V 0 b σ)^2 ∂ν.val.toMeasure) ≤ D^2

theorem Strong.letter {W V : Allowed P s} {D : ℝ} (h : Strong W V D)
    (hd : 0 < D) : LetterClose W V D := by
  intro z b
  have hh : (∫ σ, (delta W V z b σ)^2 ∂ν.val.toMeasure) ≤ D^2 := by
    rw [← delta_shift]
    exact ((delta_local W V 0 b).square.integral_translate ν (s • z)).trans_le (h.2 b)
  exact Observation.integral_abs_le_of_sq ((delta_local W V z b).memLp_two ν.val) hd.le hh

theorem Contractive.strong (h : Contractive P n i g good) {W V : Allowed P s}
    {Y Z : Allowed P (s*n)} {hn : 0 < n} {D : ℝ}
    (hi : P.applicable (s*n) i) (hg : good (s*n)) (hy : W.Follows Y hn (g s W))
    (hz : V.Follows Z hn (g s V)) (hY : Y.slot = i) (hZ : Z.slot = i)
    (hs : Strong W V D) (hd : 0 < D) : Strong Y Z (D/2) := by
  obtain ⟨hm,hl⟩ := h.step hi hg hy hz hY hZ hs.1 (hs.letter hd) hd
  exact ⟨hm,hl 0⟩

end UniqueCFT.Report.Restart
end
