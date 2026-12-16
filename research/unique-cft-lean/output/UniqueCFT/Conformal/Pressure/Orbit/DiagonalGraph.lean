module

public import UniqueCFT.Conformal.Pressure.Orbit.Basic
public import UniqueCFT.Conformal.Strict.Lift

/-! The vacuum coordinate of the two-row construction. Its projection
and its Hilbert adjoint both preserve Tomita graph pairs, including for
a singular vector in the other row. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open UniqueCFT.Modular Filter
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω ψ : H}

private theorem source_entry {A : Pair H →L[ℂ] Pair H} (ha : A ∈ algebra 2 M)
    {X : H →L[ℂ] H} (hx : entry A 0 0 = diag (Fin 2) X) (Ω ψ : H) :
    A (source Ω ψ) 0 0 = X Ω := by
  obtain ⟨Y,_,hy⟩ := mem_lift.mp (entry_mem ha 0 1)
  rw [source,slot_apply,slot_apply,map_add,PiLp.add_apply,
    ← entry_apply,← entry_apply,hx,← hy,PiLp.add_apply,diag_apply,diag_apply,
    put_apply,put_apply,ite_eq_left rfl,ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
    map_zero,add_zero]

theorem project_graph (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (ψ : H) (x y : K M Ω ψ)
    (hg : Graph (S M Ω ψ) x y) :
    Graph (standard h h') (project M Ω ψ 0 0 x) (project M Ω ψ 0 0 y) := by
  let P := (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 2 => H) 0).comp
    (PiLp.proj 2 (fun _ : Fin 2 => Aux 2 H) 0)
  let D := {z : Pair H × Pair H | Graph (standard h h') (P z.1) (P z.2)}
  have hd : IsClosed D := (Graph.closed (standard h h')).preimage
    ((P.continuous.comp continuous_fst).prodMk (P.continuous.comp continuous_snd))
  apply (corner M Ω ψ).graph_lift hg hd
  intro A ha
  obtain ⟨X,hX,hx⟩ := mem_lift.mp (entry_mem ha 0 0)
  have hs : entry (star A) 0 0 = diag (Fin 2) (star X) := by
    rw [entry_star,← hx,diag_star]
  change Graph _ (A (source Ω ψ) 0 0) (star A (source Ω ψ) 0 0)
  rw [source_entry ha hx.symm,source_entry (star_mem ha) hs]
  exact local_graph h h' hX

private def diagonal (X : H →L[ℂ] H) : Pair H →L[ℂ] Pair H :=
  diag (Fin 2) (diag (Fin 2) X) * matrixUnit 0 0

private theorem diagonal_mem {X : H →L[ℂ] H} (hx : X ∈ M) : diagonal X ∈ algebra 2 M :=
  mul_mem (le_join_left _ _ (diag_mem _ (diag_mem _ hx)))
    (le_join_right _ _ (matrixUnit_mem _ _))

omit [CompleteSpace H] in
private theorem diagonal_apply (X : H →L[ℂ] H) (x : Pair H) :
    diagonal X x = put (0 : Fin 2) (diag (Fin 2) X (x 0)) := by
  rw [diagonal,mul_apply_eq_comp,matrixUnit_apply,diag_put]

private theorem diagonal_star (X : H →L[ℂ] H) : star (diagonal X) = diagonal (star X) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    diagonal_apply,diagonal_apply,inner_put_left,inner_put_right,diag_star,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace H] in
private theorem diagonal_source (X : H →L[ℂ] H) (Ω ψ : H) :
    diagonal X (source Ω ψ) = slot 0 0 (X Ω) := by
  rw [diagonal_apply,source,slot_apply,slot_apply,slot_apply,PiLp.add_apply,put_apply,put_apply,
    ite_eq_left rfl,ite_eq_right (by decide : (0 : Fin 2) ≠ 1),add_zero,diag_put]

theorem adjoint_project (M : VonNeumannAlgebra H) (Ω ψ : H) (i j : Fin 2) (x : H) :
    ContinuousLinearMap.adjoint (project M Ω ψ i j) x =
      (K M Ω ψ).toSubmodule.orthogonalProjectionOnto (slot i j x) := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    slot_apply,inner_put_right,inner_put_right,project_apply]

theorem adjoint_project_graph (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (ψ : H) (x y : H)
    (hg : Graph (standard h h') x y) :
    Graph (S M Ω ψ) (ContinuousLinearMap.adjoint (project M Ω ψ 0 0) x)
      (ContinuousLinearMap.adjoint (project M Ω ψ 0 0) y) := by
  obtain ⟨Y,hY,hx,hy⟩ := graph_approx h h' hg
  let P := ContinuousLinearMap.adjoint (project M Ω ψ 0 0)
  have h₁ := (P.continuous.tendsto _).comp hx
  have h₂ := (P.continuous.tendsto _).comp hy
  apply (Graph.closed (S M Ω ψ)).mem_of_tendsto (h₁.prodMk_nhds h₂)
  apply Eventually.of_forall
  intro j
  let a := corner M Ω ψ
  have ht := local_graph a.cyclic a.dual (a.mem (diagonal_mem (hY j)))
  rw [a.star_compress,diagonal_star] at ht
  change Graph (S M Ω ψ) (P (Y j Ω)) (P (star (Y j) Ω))
  unfold P
  rw [adjoint_project,adjoint_project,← diagonal_source _ Ω ψ,← diagonal_source _ Ω ψ]
  exact ht

end UniqueCFT.Entropy.Pressure.Orbit
end
