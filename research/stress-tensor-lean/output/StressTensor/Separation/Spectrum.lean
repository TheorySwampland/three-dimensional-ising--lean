module

public import StressTensor.Separation.Descendant
public import StressTensor.Unitarity.Finite.Fourier
import Mathlib.Tactic.Linarith

/-! Strict angular bandwidth for every positive radial energy of an
actual conformal Ising tangent. The induction terminates at the vacuum. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open QFTInfra.Foundation UniqueCFT.Radial Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x : Space μ}

theorem primary_angular (hx : Primary hμ hcf.1 d x) (hd : 0 < d) :
    x ∈ angularSpace hμ d := by
  intro F
  exact turn_band hμ hcf (by decide) (strict_J hμ hcf hd) ⟨x,hx⟩ F

theorem angular_induction (n : ℕ) (hd : 0 < d) (hn : d ≤ (n : ℝ))
    (hx : Mode hcf.1 d x) : x ∈ angularSpace hμ d := by
  induction n generalizing d x with
  | zero => simp only [Nat.cast_zero] at hn; exact (hd.not_ge hn).elim
  | succ n ih =>
    refine mode_induction hμ hcf _ hx (fun _ hy => primary_angular hμ hcf hy hd) ?_
    intro w hw v
    rcases le_or_gt (d - 1) 0 with h|h
    · rw [descendant_nonpositive hμ hcf hw h]
      exact Submodule.zero_mem _
    rw [Nat.cast_succ] at hn
    simpa only [sub_add_cancel] using
      descendant_angular hμ hcf hw (ih h (by linarith) hw) v

/-- All matrix elements of a level have the same strict frequency cutoff.
The coordinate plane can be selected before choosing either vector. -/
theorem level_fourier (hx : Mode hcf.1 d x) (hd : 0 < d) (F : Space μ →L[ℝ] ℝ) :
    Frequencies d (fun t => (F (turn hμ 0 1 (t/2) x) : ℂ)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt d
  exact (angularSpace_iff hμ).mp (angular_induction hμ hcf n hd hn.le hx) F

theorem projected_fourier (d : ℝ) (hd : 0 < d) (x : Space μ) (F : Space μ →L[ℝ] ℝ) :
    Frequencies d (fun t => (F (turn hμ 0 1 (t/2) (component hcf.1 d x)) : ℂ)) :=
  level_fourier hμ hcf (component_mode hμ hcf d x) hd F

end StressTensor.Separation
end
