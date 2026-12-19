module

public import StressTensor.IsingIII.Generation.Lift.Polar

/-! A self-adjoint element of the smaller commutant has a projected vacuum
vector in the reflected real space. Taking matrix elements on the smaller
orbit uses only real-space closure, with no norm bound on approximants. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Lift

open UniqueCFT.Modular UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω : E} {P A D : E →L[ℂ] E}

theorem projection_idem (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection) (x : E) :
    P (P x) = P x := by
  rw [hp]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

theorem reflected (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hn : N ≤ M)
    (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection)
    (hr : ∀ x ∈ localSpace M Ω, P x ∈ localSpace N Ω)
    (hd : D ∈ N.commutant) (hs : IsSelfAdjoint D) :
    polar (standard h h') (P (D Ω)) ∈ localSpace N Ω := by
  have hps : IsSelfAdjoint P := by rw [hp]; exact isSelfAdjoint_starProjection _
  have hu : polar (standard h h') (P (D Ω)) ∈ localSpace M Ω := by
    apply (polar_mem_iff (S := standard h h')).mp
    rw [polar_twice]
    refine ClosedSubmodule.mem_symplComp_iff.mpr fun x hx => ?_
    rw [← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hps).apply_clm]
    exact ClosedSubmodule.mem_symplComp_iff.mp
      (commutant_le N Ω (selfAdjoint_mem hd hs Ω)) _ (hr x hx)
  have hv := hr _ hu
  rwa [← projection_polar h h' hn hp hr, projection_idem hp] at hv

/-- Reflection of a real vector moves through the ambient matrix element
when both tests belong to the smaller algebra. -/
theorem reflected_matrix (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hn : N ≤ M)
    (ha : A ∈ M) {X Y : E →L[ℂ] E} (hx : X ∈ N) (hy : Y ∈ N)
    {z : E} (hz : z ∈ localSpace N Ω) :
    ⟪X Ω, A (Y (polar (standard h h') z))⟫_ℂ =
      ⟪X (polar (standard h h') z), A (Y Ω)⟫_ℂ := by
  let J := modularConjugation (standard h h')
  refine closure_minimal ?_ (isClosed_eq
    (continuous_const.inner (A.continuous.comp (Y.continuous.comp J.act.continuous)))
    ((X.continuous.comp J.act.continuous).inner continuous_const)) hz
  rintro _ ⟨Z,hZ,hs,rfl⟩
  have hm : J.push Z ∈ M.commutant := by
    rw [← conjugation_image h h']
    exact J.push_mem_image (hn hZ)
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hm
  have hj : IsSelfAdjoint (J.push Z) := by
    rw [IsSelfAdjoint, ← J.push_star, hs.star_eq]
  have he (T : E →L[ℂ] E) (ht : T ∈ N) : T (J.act (Z Ω)) = J.push Z (T Ω) := by
    have hv : J.push Z Ω = J.act (Z Ω) := by
      rw [Conjugation.push_apply, show J.act Ω = Ω from modularConjugation_vacuum h h']
    rw [← hv, ← mul_apply_eq_comp, hc _ (hn ht), mul_apply_eq_comp]
  change ⟪X Ω, A (Y (J.act (Z Ω)))⟫_ℂ = ⟪X (J.act (Z Ω)), A (Y Ω)⟫_ℂ
  rw [he _ hx, he _ hy, (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hj).apply_clm,
    ← mul_apply_eq_comp A, hc _ ha, mul_apply_eq_comp]

theorem compressed_commute (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hn : N ≤ M)
    (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection)
    (hr : ∀ x ∈ localSpace M Ω, P x ∈ localSpace N Ω)
    (ha : A ∈ M) (hd : D ∈ N.commutant) (hs : IsSelfAdjoint D) :
    Commute (P * D * P) (P * A * P) := by
  have hc (X : E →L[ℂ] E) (hx : X ∈ N) : X (P (D Ω)) = P (D (X Ω)) := by
    rw [← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp (projection_mem hp) _ hx,
      mul_apply_eq_comp, ← mul_apply_eq_comp X,
      VonNeumannAlgebra.mem_commutant_iff.mp hd _ hx, mul_apply_eq_comp]
  have ht (u v : E) (hu : u ∈ (complexOrbit N Ω).topologicalClosure)
      (hv : v ∈ (complexOrbit N Ω).topologicalClosure) :
      ⟪u, A (P (D v))⟫_ℂ = ⟪P (D u), A v⟫_ℂ := by
    refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
      ((P.continuous.comp D.continuous).inner continuous_const)) hu
    rintro _ ⟨X,hX,rfl⟩
    refine closure_minimal ?_ (isClosed_eq (continuous_const.inner
      (A.continuous.comp (P.continuous.comp D.continuous)))
      (continuous_const.inner A.continuous)) hv
    rintro _ ⟨Y,hY,rfl⟩
    have he := reflected_matrix h h' hn ha hX hY (reflected h h' hn hp hr hd hs)
    rw [polar_twice, hc _ hX, hc _ hY] at he
    exact he
  have hm (x : E) : P x ∈ (complexOrbit N Ω).topologicalClosure := by
    rw [hp]
    exact Submodule.starProjection_apply_mem _ _
  have hps : IsSelfAdjoint P := by rw [hp]; exact isSelfAdjoint_starProjection _
  have hsP := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hps).apply_clm
  have hsD := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs).apply_clm
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, P (D (P (P (A (P y)))))⟫_ℂ = ⟪x, P (A (P (P (D (P y)))))⟫_ℂ
  rw [projection_idem hp, projection_idem hp, ← hsP x, ← hsP x, ← hsD, ← hsP]
  exact (ht _ _ (hm x) (hm y)).symm

end StressTensor.IsingIII.Generation.Lift
end
