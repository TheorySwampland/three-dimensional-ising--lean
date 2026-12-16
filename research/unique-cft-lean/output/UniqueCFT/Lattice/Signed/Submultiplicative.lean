module

public import UniqueCFT.Lattice.Signed.Composition
public import UniqueCFT.Lattice.Signed.Factor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Submultiplicativity at every fixed center in the infinite
critical state. The two intermediate test functions are indicators
of individual shell patterns. No enumeration factor enters the bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Entropy MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Transfer (shell mem_shell separates_shell)

/-- An unnormalized second determinantal bound at one annulus. -/
def SignedDeterminantAt (ν : CriticalState) (o : Site) (r R : ℕ) (C : ℝ) : Prop :=
  ∀ U V : Finset Site, (∀ x ∈ U, latticeRadius (x-o) ≤ r) →
    (∀ x ∈ V, R ≤ latticeRadius (x-o)) →
  ∀ F G H J : SpinConfiguration → ℝ,
    SpinLocal U F → SpinLocal U G → SpinLocal V H → SpinLocal V J →
    |spinCov ν F H * spinCov ν G J - spinCov ν F J * spinCov ν G H| ≤
      C * (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |G σ| ∂ν.val.toMeasure) *
      (∫ σ, |H σ| ∂ν.val.toMeasure) * (∫ σ, |J σ| ∂ν.val.toMeasure)

namespace SignedDeterminantAt

variable {ν : CriticalState} {o : Site} {r s R : ℕ} {K L : ℝ}

theorem mono (h : SignedDeterminantAt ν o r R K) (hkl : K ≤ L) :
    SignedDeterminantAt ν o r R L := by
  intro U V hu hv F G H J hf hg hh hj
  have hpos (f : SpinConfiguration → ℝ) : 0 ≤ ∫ σ, |f σ| ∂ν.val.toMeasure :=
    integral_nonneg fun _ => abs_nonneg _
  exact (h U V hu hv F G H J hf hg hh hj).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkl (hpos F)) (hpos G))
      (hpos H)) (hpos J))

theorem compose (h : SignedDeterminantAt ν o r s K)
    (h' : SignedDeterminantAt ν o s R L) (hrs : r < s) (hsR : s ≤ R) (hK : 0 ≤ K) :
    SignedDeterminantAt ν o r R (K * L / 2) := by
  intro U V hu hv F G H J hf hg hh hj
  let W := shell o s
  let p (i : Pattern W) := ν.val.toMeasure.real (cylinder i)
  let A (i : Pattern W) := spinCov ν F (patternInd i)
  let B (i : Pattern W) := spinCov ν G (patternInd i)
  let C (i : Pattern W) := spinCov ν (patternInd i) H
  let D (i : Pattern W) := spinCov ν (patternInd i) J
  let l (f : SpinConfiguration → ℝ) := ∫ σ, |f σ| ∂ν.val.toMeasure
  have hn (f : SpinConfiguration → ℝ) : 0 ≤ l f := integral_nonneg fun _ => abs_nonneg _
  have hs : Entropy.Transfer.Separates ν.val U W V :=
    separates_shell ν (fun x hx => (hu x hx).trans_lt hrs) (fun x hx => hsR.trans (hv x hx))
  have hx (i j : Pattern W) :
      |A i * B j - A j * B i| ≤ K * l F * l G * p i * p j := by
    have ha := h U W hu (fun _ h => (mem_shell.mp h).ge) F G _ _
      hf hg (patternInd_local i) (patternInd_local j)
    rw [patternInd_abs, patternInd_abs] at ha
    exact ha
  have hy (i j : Pattern W) :
      |C i * D j - C j * D i| ≤ L * l H * l J * p i * p j := by
    have hb := h' W V (fun _ h => (mem_shell.mp h).le) hv _ _ H J
      (patternInd_local i) (patternInd_local j) hh hj
    rw [patternInd_abs, patternInd_abs] at hb
    rw [mul_comm (C j) (D i)]
    exact hb.trans_eq (by unfold p l; ring)
  rw [spinCov_shell ν hs hf hh, spinCov_shell ν hs hg hj,
    spinCov_shell ν hs hf hj, spinCov_shell ν hs hg hh]
  exact (minor_composition (p := p) (Report.pattern_positive ν) (Entropy.Transfer.sum_pattern ν.val W)
    (mul_nonneg (mul_nonneg hK (hn F)) (hn G)) A B C D hx hy).trans_eq (by unfold l; ring)

end SignedDeterminantAt
end UniqueCFT.Mixing
end
