module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Conservation.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Weight
import StressTensor.IsingIII.WardCharge.Swap
import Mathlib.Tactic.Ring

/-! Fixing all but the first two indices produces a conserved current
at the same energy. This exposes the two-index interface for fluxes. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

theorem slice_conserved {n : ℕ} {J : Index (n+2) → Space μ}
    (hs : Symmetric J) (ht : Tracefree J) (hc : Covariant hμ J)
    (hp : ∀ v, UniqueCFT.Radial.Primary hμ hcf.1 ((n : ℝ) + 3) (J v)) (w : Index n) :
    Conserved hμ hcf.1 ((n : ℝ) + 3) (slice J w) := by
  refine ⟨?_, fun i j => (hp (Fin.cons i (Fin.cons j w))).mode, ?_⟩
  · intro i j
    have h := hs (Fin.cons i (Fin.cons j w)) (Equiv.swap 0 (Fin.succ 0))
    rw [WardCharge.cons_swap] at h
    exact h.symm
  intro j
  have he : ((n+1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by
    rw [Nat.cast_succ]
    ring
  have h := divergence hμ hcf (n := n+1) hs ht hc (by rw [he]; exact hp) (Fin.cons j w)
  rw [he] at h
  exact h

end StressTensor.IsingIII.RadialSpin.Odd.Rank
