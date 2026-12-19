module

public import StressTensor.IsingIII.EvenCurrent.Transport.Direction
import StressTensor.Unitarity.Turn.Conjugate
import StressTensor.IsingIII.RadialSpin.Odd.Rank.Turn.Main

/-! Rotating ordered derivative words. Each new letter transforms as
one additional Cartesian index while the derivative acts linearly on
the rotated tail at its own energy. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin.Odd

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {u : Space μ}

/-- All ordered Cartesian derivatives of a reflection-fixed scalar form
a covariant array. The statement includes the empty word. -/
theorem word_covariant (hu : Mode hcf.1 d u) (hv : ∀ w, reflect hμ w u = u) (m : ℕ) :
    Rank.Covariant hμ (word hμ hcf.1 d u m) := by
  induction m with
  | zero =>
    intro i j _ t v
    rw [Rank.rotate_empty, word, turn_apply, hv, hv]
  | succ m ih =>
    intro i j hij t v
    obtain ⟨⟨b, z⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 3)).surjective v
    have hz := word_mode hμ hcf hu m z
    have ht : Mode hcf.1 (d + (m : ℝ)) (turn hμ i j t (word hμ hcf.1 d u m z)) :=
      (hz.reflect_mode hμ _).reflect_mode hμ _
    rw [Fin.consEquiv_apply, Rank.rotate_cons, word, Fin.cons_zero, Fin.tail_cons,
      Unitarity.turn_descendant hμ hcf, descendant_axes hμ hcf ht, ih i j hij t z]
    refine Finset.sum_congr rfl fun k _ => congrArg (_ • ·) ?_
    simp only [Rank.rotate, word, Fin.cons_zero, Fin.tail_cons]
    exact descendant_sum hμ hcf (word_mode hμ hcf hu m) _ _

end StressTensor.IsingIII.EvenCurrent
end
