module

public import UniqueCFT.Entropy.Purification.Perpendicular
public import UniqueCFT.Entropy.Purification.Complement
public import UniqueCFT.Entropy.Purification.Split

/-! Row duality for a finite matrix factor and an arbitrary partner.
Only the source belongs to the original algebra orbit. The vacuum may
be noncyclic, and even zero weights are allowed outside the chosen row. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {F M : VonNeumannAlgebra H} {n : ℕ} {t p : ℝ}

namespace Purification

/-- Reciprocity for any source from the orbit, independent of the
chosen finite amplification and of its reference vector. -/
theorem score_duality (ξ : H) (η : Space ι H) {A : H →L[ℂ] H} (ha : A ∈ M)
    (ht : 0 < t) (hp : 0 < p) :
    t * directScore M ξ η (A ξ) t p +
      (p^2/t) * dualScore M ξ η (A ξ) (p^2/t) p = ‖A ξ‖ ^ 2 :=
  score_split M ξ η (A ξ) ht hp (common_perp ht hp (div_pos (pow_pos hp _) ht) ha)

end Purification

/-- The two resolvents at reciprocal parameters recover the marginal
weight exactly. No diagonalization or commutation hypothesis is required
for this identity before summing the rows. -/
theorem Chart.row_duality (e : Chart F n) (Ω : H) (P : VonNeumannAlgebra H) (i : Fin n)
    (ht : 0 < t) (hp : 0 < e.spectrum.weights Ω i) :
    t * e.rowResolvent Ω P i t + (e.spectrum.weights Ω i ^ 2 / t) *
      e.rowResolvent Ω (cap P F) i (e.spectrum.weights Ω i ^ 2 / t) =
      e.spectrum.weights Ω i := by
  rw [e.rowResolvent_direct Ω P i, e.rowResolvent_dual Ω P i (div_pos (pow_pos hp 2) ht)]
  exact Purification.score_duality Ω (e.rowVector Ω i)
    (le_join_left F P (e.unit_mem i i)) ht hp

end UniqueCFT.Entropy.PulseWord.Algebra
end
