module

public import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Tactic.Module

/-! The intersection of the two algebraic vacuum orbits is dense.
Smooth self-adjoint elements admit a bounded right representative by
reflection at the midpoint of the modular strip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open ClosedSubmodule Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : VonNeumannAlgebra H} {Ω : H}

theorem dense_common_orbit (hQ : Cyclic Q Ω) (hQ' : Cyclic Q.commutant Ω)
    {K : ClosedSubmodule ℂ H}
    (h : ∀ Y ∈ Q, ∀ B ∈ Q.commutant, Y Ω = B Ω → Y Ω ∈ K) (x : H) : x ∈ K := by
  let S := standard hQ hQ'
  let J := modularConjugation S
  have hr {u : H} (hu : u ∈ S.toClosedSubmodule) : u ∈ K := by
    obtain ⟨A,hA,ha⟩ := smoothCore hQ hQ' u hu
    refine K.isClosed.mem_of_tendsto ha (Eventually.of_forall fun n => ?_)
    have hb : J.push (A n (1/2)) ∈ Q.commutant := by
      rw [← conjugation_image hQ hQ']
      exact J.push_mem_image ((hA n).mem _)
    apply h _ ((hA n).mem _) _ hb
    rw [J.push_apply, show J.act Ω = Ω from modularConjugation_vacuum hQ hQ',
      ← (hA n).reflect]
    exact (J.twice _).symm
  refine closure_minimal ?_ K.isClosed (Graph.dense S x)
  rintro u ⟨v,hv⟩
  obtain ⟨w,hw,he⟩ := mem_mulI_iff.mp hv.2
  have hm := K.smul_mem (1/2 : ℂ) (K.add_mem (hr hv.1) (K.smul_mem Complex.I (hr hw)))
  rwa [← he, show (1/2 : ℂ) • (u + v + (u - v)) = u by module] at hm

end UniqueCFT.Modular
end
