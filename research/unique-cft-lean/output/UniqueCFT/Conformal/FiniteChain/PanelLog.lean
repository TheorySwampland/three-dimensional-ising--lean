module

public import UniqueCFT.Conformal.FiniteChain.CornerLog
public import UniqueCFT.Conformal.FiniteChain.Triangle

/-! The three off-diagonal matrix units give the three relative
entropies on a common standard corner. A transport identity for their
modular matrix coefficients implies the chain rule. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel

open UniqueCFT.Modular Set MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The relative entropy chain for three rows of a panel, with
integrability stated directly for the original variational scores. -/
theorem relative_add (r : Panel H) (N : VonNeumannAlgebra H) (c : Corner (r.algebra N) r.vacuum)
    (x y z : c.K)
    (hx : x.val = r.block 1 0 1 r.vacuum)
    (hy : y.val = r.block 2 1 1 r.vacuum)
    (hz : z.val = r.block 2 0 1 r.vacuum)
    (V : ℝ → c.K →L[ℂ] c.K)
    (hxy : ∀ t, V t (motion (standard c.cyclic c.dual) t x) =
      motion (standard c.cyclic c.dual) t z)
    (hV : ∀ t, star (V t) (V t x) = x)
    (hI : ∀ t, ⟪z, V t x⟫_ℂ = ⟪y, motion (standard c.cyclic c.dual) t y⟫_ℂ)
    (h₀ : (r.row 0).form 1 = 1) (h₁ : (r.row 1).form 1 = 1)
    (hi : IntegrableOn (Kosaki.integrand (score N (r.row 0).form (r.row 1).form)) (Ioi 0))
    (hj : IntegrableOn (Kosaki.integrand (score N (r.row 1).form (r.row 2).form)) (Ioi 0))
    (hk : IntegrableOn (Kosaki.integrand (score N (r.row 0).form (r.row 2).form)) (Ioi 0)) :
    relative N (r.row 0).form (r.row 2).form =
      relative N (r.row 0).form (r.row 1).form + relative N (r.row 1).form (r.row 2).form := by
  obtain ⟨hu, hi', he⟩ := r.unit_entropy N c 1 0 x hx h₀ hi
  obtain ⟨hv, hj', hf⟩ := r.unit_entropy N c 2 1 y hy h₁ hj
  obtain ⟨hw, hk', hg⟩ := r.unit_entropy N c 2 0 z hz h₀ hk
  rw [← hg, ← he, ← hf]
  exact entropy_add _ x y z V hu hv hw hxy hV hI hi' hj' hk'

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel
end
