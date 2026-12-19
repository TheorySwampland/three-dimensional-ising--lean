module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
public import UniqueCFT.Conformal.Radial.Descendant

/-! Ordered Cartesian derivatives of a radial state. The head index is
the outer derivative, in the convention of the iterated Fréchet derivative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin.Odd

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)

/-- Iterate translations, increasing the radial exponent at each step. -/
def word (d : ℝ) (u : Space μ) : (m : ℕ) → Rank.Index m → Space μ
  | 0, _ => u
  | m+1, v => descendant hμ hs (d + (m : ℝ)) (axis (v 0))
      (word d u m (Fin.tail v))

theorem word_mode {u : Space μ} (hu : Mode hcf.1 d u) (m : ℕ) (v : Rank.Index m) :
    Mode hcf.1 (d + (m : ℝ)) (word hμ hcf.1 d u m v) := by
  induction m with
  | zero => simpa only [word, Nat.cast_zero, add_zero] using hu
  | succ m ih =>
    rw [word, Nat.cast_succ, ← add_assoc]
    exact descendant_mode hμ hcf (ih _) _

end StressTensor.IsingIII.EvenCurrent
end
