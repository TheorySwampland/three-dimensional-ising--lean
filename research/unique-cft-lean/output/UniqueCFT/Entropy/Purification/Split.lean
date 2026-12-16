module

public import UniqueCFT.Entropy.Purification.Orthogonal
public import UniqueCFT.Entropy.Purification.Scale
import Mathlib.Tactic.Positivity

/-! Complementary variational scores exhaust the norm of a source
which is perpendicular to the common orthogonal complement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Purification

open Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} [Fintype ι]

theorem score_split (M : VonNeumannAlgebra H) (ξ : H) (η : Space ι H) (δ : H)
    {t p : ℝ} (ht : 0 < t) (hp : 0 < p)
    (hc : ∀ w : Pair ι H,
      (∀ X : ↥M, (inner ℂ w (direct ξ η t p X.val)).re = 0) →
      (∀ B : ↥(intertwiners ι M), (inner ℂ w (dual ξ η (p^2/t) p B.val)).re = 0) →
      (inner ℂ w (pair δ (0 : Space ι H))).re = 0) :
    t * directScore M ξ η δ t p + (p^2/t) * dualScore M ξ η δ (p^2/t) p = ‖δ‖^2 := by
  let : InnerProductSpace ℝ (Pair ι H) := InnerProductSpace.complexToReal
  have hn : ‖pair δ (0 : Space ι H)‖^2 = ‖δ‖^2 := by
    change ‖WithLp.toLp 2 (δ,(0 : Space ι H))‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [← direct_gain M ξ η δ ht hp, ← dual_gain M ξ η δ (show 0 < p^2/t by positivity) hp,
    ← hn]
  exact gain_split (pair δ (0 : Space ι H)) _ _ _ _ (range_direct M ξ η t p)
    (range_dual M ξ η (p^2/t) p) (direct_orthogonal_dual M ξ η ht hp) hc

end UniqueCFT.Entropy.PulseWord.Algebra.Purification
end
