module

public import UniqueCFT.Conformal.FiniteChain.CornerScore
public import UniqueCFT.Analysis.Modular.Logarithm.Score
public import UniqueCFT.Entropy.FiniteChain.PanelScore

/-! Resolvents on a standard corner and the relative entropy carried
by a matrix unit between two rows. The test problem is computed in
the original algebra, before restricting to the corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm Set MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Corner

variable {M : VonNeumannAlgebra H} {Ω : H} (c : Corner M Ω) (x : c.K)

/-- Passing to the support keeps the value of every positive resolvent. -/
theorem resValue_eq {t : ℝ} (ht : 0 < t) :
    resValue (standard c.cyclic c.dual) x t = ⨆ X : ↥M,
      2 * (inner ℂ x.val (X.val Ω)).re - (t * ‖X.val Ω‖ ^ 2 + ‖star X.val Ω‖ ^ 2) :=
  (Logarithm.resValue_eq c.cyclic c.dual x ht).trans (c.score_eq x ht)

/-- A unit vector with a prescribed scalar resolvent has the corresponding
Kosaki entropy. Only equality on the positive half-axis is required. -/
theorem entropy_eq {G : ℝ → ℝ} (hx : ‖x‖ = 1)
    (hg : ∀ t : ℝ, 0 < t → resValue (standard c.cyclic c.dual) x t = G t)
    (hi : IntegrableOn (Kosaki.integrand G) (Ioi 0)) :
    IntegrableOn (gap (standard c.cyclic c.dual) x) (Ioi 0) ∧
      entropy (standard c.cyclic c.dual) x = Kosaki.entropyIntegral G := by
  have he : EqOn (gap (standard c.cyclic c.dual) x) (Kosaki.integrand G) (Ioi 0) := by
    intro t ht
    rw [gap, hg t ht, hx, one_pow, Kosaki.integrand]
  exact ⟨hi.congr_fun he.symm measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi he⟩

end Corner

namespace Panel

variable (r : Panel H) (N : VonNeumannAlgebra H) (c : Corner (r.algebra N) r.vacuum)
    (i j : Fin 3) (x : c.K) (hx : x.val = r.block i j 1 r.vacuum)

include hx

/-- The column gives the first state and the row gives the reference. -/
theorem unit_resValue {t : ℝ} (ht : 0 < t) :
    resValue (standard c.cyclic c.dual) x t =
      FiniteChain.score N (r.row j).form (r.row i).form t := by
  rw [c.resValue_eq x ht, hx]
  exact r.unit_score N i j ht

/-- The unit joining two rows carries precisely their relative entropy,
including integrability of the modular resolvent gap. -/
theorem unit_entropy (h : (r.row j).form 1 = 1)
    (hi : IntegrableOn (Kosaki.integrand (FiniteChain.score N (r.row j).form (r.row i).form))
      (Ioi 0)) :
    ‖x‖ = 1 ∧ IntegrableOn (gap (standard c.cyclic c.dual) x) (Ioi 0) ∧
      entropy (standard c.cyclic c.dual) x =
        FiniteChain.relative N (r.row j).form (r.row i).form := by
  have hn : ‖x‖ = 1 := by
    change ‖x.val‖ = 1
    rw [hx, r.unit_norm i j h]
  exact ⟨hn, c.entropy_eq x hn (fun _ ht => r.unit_resValue N c i j x hx ht) hi⟩

end Panel

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain
end
