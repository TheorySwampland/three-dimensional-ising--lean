module

public import UniqueCFT.Lattice.Report.FineSupport

/-! Exact realization of a block step on its new microscopic support.
The input law is integrated first, and the next state retains no raw
spin information from an omitted fine cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Allowed

open MeasureTheory Filter QFTModel.Ising3D Mixing
open Entropy (Pattern readPattern)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {i : P.menu.I} {t : ℝ} (W : Allowed P s)

/-- The actual pattern rule at the new width. -/
def coarse (n : ℕ) (i : P.menu.I) (t : ℝ) (x : Pattern (P.domain (s*n) i)) : Law P.menu.A :=
  W.output n i t (extendSpin _ x)

theorem coarse_eq (hf : (P.menu.rule i).Fits n) (t : ℝ) (σ : SpinConfiguration) :
    W.coarse n i t (readPattern (P.domain (s*n) i) σ) = W.output n i t σ := by
  apply W.output_local hf
  intro x hx
  simp [extendSpin, hx, readPattern]

theorem coarse_flip (hf : (P.menu.rule i).Fits n) (t : ℝ)
    (x : Pattern (P.domain (s*n) i)) (b : P.menu.A) :
    (W.coarse n i t (reversePattern x)).mass (P.menu.flip b) = (W.coarse n i t x).mass b := by
  unfold coarse
  rw [← W.output_flip n i t (extendSpin _ x) b]
  apply congrArg (fun q : Law P.menu.A => q.mass (P.menu.flip b))
  apply W.output_local hf
  intro z hz
  simp [extendSpin, reversePattern, hz]

/-- Error is measured in the original infinite critical state. -/
def error (n : ℕ) (i : P.menu.I) (t : ℝ) : ℝ :=
  ∫ σ, ((P.menu.rule i).sensor.read (normalizedMagnetization ν p ((s*n:ℕ):ℝ)⁻¹ σ)).distance
    (W.output n i t σ) ∂ν.val.toMeasure

theorem error_pattern (hi : P.applicable (s*n) i) (hf : (P.menu.rule i).Fits n) (t : ℝ) :
    (microscopic ν (P.domain (s*n) i)).mean (fun x =>
      (P.target (s*n) i x).distance (W.coarse n i t x)) = W.error n i t := by
  rw [micro_mean]
  unfold error
  apply integral_congr_ae
  exact ae_of_all _ fun σ => congrArg₂ Law.distance
    ((P.menu.rule i).sensor.rule_eq ν p hi.2.2.1.1 σ) (W.coarse_eq hf t σ)

/-- The one-step acceptance test involves the current fine channel only.
The allowable radius does not shrink with the number of steps. -/
def advance (hi : P.applicable (s*n) i) (hf : (P.menu.rule i).Fits n)
    (he : W.error n i t ≤ P.menu.slack) : Allowed P (s*n) where
  slot := i
  applies := hi
  table := W.coarse n i t
  lower _ b := (half_le_self P.menu.pos.le).trans (W.output_lower n i t _ b)
  flip := W.coarse_flip hf t
  near := (W.error_pattern hi hf t).trans_le he

/-- Conditional on the original spins, the new translated letter is a
fresh application of the block rule to the former translated table. -/
theorem advance_kernel (hi : P.applicable (s*n) i) (hf : (P.menu.rule i).Fits n)
    (he : W.error n i t ≤ P.menu.slack) (z : Site) (σ : SpinConfiguration) :
    ((W.advance hi hf he).copies z).kernel σ =
      W.output n i t (fun x => σ (x + (s*n) • z)) :=
  W.coarse_eq hf t _

end UniqueCFT.Report.Allowed
end
