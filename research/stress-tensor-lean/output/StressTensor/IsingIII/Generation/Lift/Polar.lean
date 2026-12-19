module

public import UniqueCFT.Analysis.Modular.Borchers.Graph
public import UniqueCFT.Analysis.Modular.Generation.Pair
public import UniqueCFT.Conformal.Modular.Tomita

/-! The projection onto the smaller vacuum orbit reduces the smaller algebra.
If it also projects the ambient real space into the smaller real space, then
it commutes with modular conjugation. Agreement on the vacuum consequently
determines the compressed action on the entire closed orbit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Lift

open UniqueCFT.Modular UniqueCFT.Entropy.PulseWord.Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω : E} {P A B : E →L[ℂ] E}


theorem projection_mem (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection) :
    P ∈ N.commutant := by
  rw [hp]
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection
    N.commutant).mpr
  rw [VonNeumannAlgebra.commutant_commutant]
  intro X hX
  rw [Module.End.mem_invtSubmodule, Submodule.range_starProjection]
  intro x hx
  refine closure_minimal ?_ ((complexOrbit N Ω).isClosed_topologicalClosure.preimage
    X.continuous) hx
  rintro _ ⟨Y,hY,rfl⟩
  exact subset_closure (show X (Y Ω) ∈ (complexOrbit N Ω : Set E) from
    ⟨X * Y, mul_mem hX hY, rfl⟩)

theorem projection_vacuum (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection) :
    P Ω = Ω := by
  rw [hp]
  exact Submodule.starProjection_eq_self_iff.mpr
    (subset_closure (show Ω ∈ (complexOrbit N Ω : Set E) from ⟨1,one_mem N,rfl⟩))

theorem projection_polar (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hn : N ≤ M)
    (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection)
    (hr : ∀ x ∈ localSpace M Ω, P x ∈ localSpace N Ω) (x : E) :
    polar (standard h h') (P x) = P (polar (standard h h') x) := by
  let S := standard h h'
  have hg (u v : E) (hu : Graph S u v) : Graph S (P u) (P v) :=
    hu.map_of_invariant P fun z hz => localSpace_mono hn Ω (hr z hz)
  have ha : ContinuousLinearMap.adjoint P = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hp]
    exact (isSelfAdjoint_starProjection _).star_eq
  exact polar_of_graph_pair S S P P hg (by rw [ha]; exact hg) x

/-- The reflected orbit is total in the range of the projection. Its
operators commute with both the ambient algebra and the projection. -/
theorem agreement (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hn : N ≤ M)
    (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection)
    (hr : ∀ x ∈ localSpace M Ω, P x ∈ localSpace N Ω)
    (ha : A ∈ M) (hb : B ∈ N) (he : B Ω = P (A Ω)) (x : E) :
    B (P x) = P (A (P x)) := by
  let J := modularConjugation (standard h h')
  have hj (v : E) : J.act (P v) = P (J.act v) := projection_polar h h' hn hp hr v
  have hJ : J.push P = P := by
    apply ContinuousLinearMap.ext
    intro v
    rw [Conjugation.push_apply, hj, J.twice]
  have hu (y : E) (hy : y ∈ (complexOrbit N Ω).topologicalClosure) :
      B (J.act y) = P (A (J.act y)) := by
    refine closure_minimal ?_ (isClosed_eq (B.continuous.comp J.act.continuous)
      (P.continuous.comp (A.continuous.comp J.act.continuous))) hy
    rintro _ ⟨X,hX,rfl⟩
    have hx : J.push X ∈ M.commutant := by
      rw [← conjugation_image h h']
      exact J.push_mem_image (hn hX)
    have hc := VonNeumannAlgebra.mem_commutant_iff.mp hx
    have hd := J.push_commute (VonNeumannAlgebra.mem_commutant_iff.mp (projection_mem hp) X hX)
    rw [hJ] at hd
    have hv : J.push X Ω = J.act (X Ω) := by
      rw [Conjugation.push_apply, show J.act Ω = Ω from modularConjugation_vacuum h h']
    change B (J.act (X Ω)) = P (A (J.act (X Ω)))
    rw [← hv, ← mul_apply_eq_comp B, hc _ (hn hb), mul_apply_eq_comp, he,
      ← mul_apply_eq_comp A, hc _ ha, mul_apply_eq_comp,
      ← mul_apply_eq_comp (J.push X), hd, mul_apply_eq_comp]
  have ht := hu (P (J.act x)) (by rw [hp]; exact Submodule.starProjection_apply_mem _ _)
  rwa [hj, J.twice] at ht


end StressTensor.IsingIII.Generation.Lift
end
