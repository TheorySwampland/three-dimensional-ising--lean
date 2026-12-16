module

public import UniqueCFT.Conformal.Pressure.Orbit.Coordinate
public import UniqueCFT.Conformal.Pressure.Orbit.Diagonal

/-! The two outer physical coordinates intertwine the indicated
diagonal actions. The resulting matrix coefficients belong to the
physical algebra or its commutant even for a singular second vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω ψ : H}

def physicalOp (X : H →L[ℂ] H) : Pair H →L[ℂ] Pair H := diag (Fin 2) (diag (Fin 2) X)

theorem physical_left {X : H →L[ℂ] H} (hX : X ∈ M) : physicalOp X ∈ algebra 2 M :=
  le_join_left _ _ (diag_mem _ (diag_mem _ hX))

theorem physical_right {X : H →L[ℂ] H} (hX : X ∈ M.commutant) :
    physicalOp X ∈ (algebra 2 M).commutant := by
  have ha : Apart M M.commutant := by rw [Apart, VonNeumannAlgebra.commutant_commutant]
  exact (ampli_apart (Fin 2) (lift_apart _ ha)).symm (diag_mem _ (diag_mem _ hX))

theorem physical_star (X : H →L[ℂ] H) : star (physicalOp X) = physicalOp (star X) := by
  rw [physicalOp, physicalOp, ← diag_star, ← diag_star]

private theorem project_eq {L : ClosedSubmodule ℂ (Pair H)} {i j : Fin 2}
    (h : ∀ u : H, slot i j u ∈ L) (w : Pair H) :
    L.toSubmodule.starProjection w i j = w i j := by
  apply ext_inner_right ℂ
  intro z
  have ht := L.toSubmodule.inner_starProjection_left_eq_right w (slot i j z)
  rw [Submodule.starProjection_eq_self_iff.mpr (h z), slot_apply,
    inner_put_right, inner_put_right, inner_put_right, inner_put_right] at ht
  exact ht

theorem intertwine_left (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)
    {X : H →L[ℂ] H} (hX : X ∈ M) (j : Fin 2) (v : K M Ω ψ) :
    project M Ω ψ 0 j ((corner M Ω ψ).compress (physicalOp X) v) =
      X (project M Ω ψ 0 j v) := by
  have he := Support.compression _ (source Ω ψ) (physical_left hX) v
  exact (congrArg (fun w : Pair H => w 0 j) he).trans
    (project_eq (first_row h' ψ j) (physicalOp X v.val))

theorem intertwine_right (h : UniqueCFT.Modular.Cyclic M Ω)
    {X : H →L[ℂ] H} (hX : X ∈ M.commutant) (i : Fin 2) (v : K M Ω ψ) :
    project M Ω ψ i 0 ((corner M Ω ψ).compress (physicalOp X) v) =
      X (project M Ω ψ i 0 v) := by
  have he := Support.compression _ (source Ω ψ) (physical_right hX)
  rw [Support.space_commutant] at he
  have hs : ∀ z, slot i 0 z ∈
      Support.orbit (algebra 2 M).commutant.commutant (source Ω ψ) := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact first_column h ψ i
  exact (congrArg (fun w : Pair H => w i 0) (he v)).trans
    (project_eq hs (physicalOp X v.val))

private theorem coeff_commute {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {P Q : E →L[ℂ] H} {X : H →L[ℂ] H} {Y W : E →L[ℂ] E}
    (hp : ∀ v, P (Y v) = X (P v)) (hq : ∀ v, Q (star Y v) = star X (Q v))
    (hw : Y * W = W * Y) :
    X * (P.comp (W.comp Q.adjoint)) = (P.comp (W.comp Q.adjoint)) * X := by
  have he (u : H) : Y (Q.adjoint u) = Q.adjoint (X u) := by
    apply ext_inner_left ℂ
    intro v
    rw [← ContinuousLinearMap.adjoint_inner_left Y, ← ContinuousLinearMap.star_eq_adjoint Y,
      ContinuousLinearMap.adjoint_inner_right, hq, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  apply ContinuousLinearMap.ext
  intro u
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← hp, ← mul_apply_eq_comp, hw, mul_apply_eq_comp, he]
  rfl

theorem coeff_left (h : UniqueCFT.Modular.Cyclic M Ω) {W : K M Ω ψ →L[ℂ] K M Ω ψ}
    (hw : W ∈ (corner M Ω ψ).algebra) :
    (project M Ω ψ 0 0).comp (W.comp (project M Ω ψ 1 0).adjoint) ∈ M := by
  apply (show M.commutant.commutant ≤ M by rw [VonNeumannAlgebra.commutant_commutant])
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro X hX
  apply coeff_commute (intertwine_right h hX 0)
  · intro v
    rw [Corner.star_compress, physical_star]
    exact intertwine_right h (star_mem hX) 1 v
  · exact (VonNeumannAlgebra.mem_commutant_iff.mp
      (Support.compress_dual _ _ (physical_right hX)) W hw).symm

theorem coeff_right (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)
    {W : K M Ω ψ →L[ℂ] K M Ω ψ} (hw : W ∈ (corner M Ω ψ).algebra.commutant) :
    (project M Ω ψ 0 0).comp (W.comp (project M Ω ψ 0 1).adjoint) ∈ M.commutant := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro X hX
  apply coeff_commute (intertwine_left h' hX 0)
  · intro v
    rw [Corner.star_compress, physical_star]
    exact intertwine_left h' (star_mem hX) 1 v
  · exact VonNeumannAlgebra.mem_commutant_iff.mp hw _ ((corner M Ω ψ).mem (physical_left hX))

end UniqueCFT.Entropy.Pressure.Orbit
end

