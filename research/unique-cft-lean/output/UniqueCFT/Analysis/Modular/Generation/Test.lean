module

public import UniqueCFT.Analysis.Modular.Generation.Core
public import UniqueCFT.Analysis.Modular.Generation.Family

/-! Testing algebraic identities on a smooth family. Linear identities on
smooth vacuum vectors decide bounded operators. For commutation on the
vacuum, both halves of graph convergence enter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω : E} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

theorem SmoothFamily.selfAdjoint {A : ℂ → E →L[ℂ] E} (hA : SmoothFamily h h' A) :
    IsSelfAdjoint (A 0) := by
  rw [IsSelfAdjoint, hA.adj, map_zero, neg_zero]

namespace SmoothCore

variable (hc : SmoothCore h h')

include hc

theorem approx {U : Submodule ℂ (E →L[ℂ] E)}
    (hu : ∀ X, SmoothFamily h h' X → X 0 ∈ U) {A : E →L[ℂ] E} (hA : A ∈ M) :
    ∃ X : ℕ → E →L[ℂ] E, (∀ n, X n ∈ M ∧ X n ∈ U) ∧
      Tendsto (fun n => X n Ω) atTop (𝓝 (A Ω)) ∧
      Tendsto (fun n => star (X n) Ω) atTop (𝓝 (star A Ω)) := by
  refine graph_approx_of_real ?_ hA
  intro x hx
  obtain ⟨X, hX, ht⟩ := hc x hx
  exact ⟨fun n => X n 0, fun n =>
    ⟨(hX n).mem 0, hu _ (hX n), (hX n).selfAdjoint⟩, ht⟩

theorem inclusion (hm : ∀ X, SmoothFamily h h' X → X 0 ∈ N) : M ≤ N :=
  inclusion_of_graph_approx h' fun _ hA =>
    hc.approx (U := N.toStarSubalgebra.toSubalgebra.toSubmodule) hm hA

/-- Smooth vacuum vectors are total for testing bounded linear maps. -/
theorem equalizer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E →L[ℂ] F}
    (he : ∀ X, SmoothFamily h h' X → f (X 0 Ω) = g (X 0 Ω)) : f = g := by
  let U : Submodule ℂ (E →L[ℂ] E) := {
    carrier := {X | f (X Ω) = g (X Ω)}
    zero_mem' := by simp
    add_mem' := by
      intro X Y hX hY
      exact (map_add f _ _).trans ((congrArg₂ (· + ·) hX hY).trans (map_add g _ _).symm)
    smul_mem' := by
      intro c X hX
      exact (map_smul f c _).trans ((congrArg (c • ·) hX).trans (map_smul g c _).symm) }
  apply ContinuousLinearMap.ext
  suffices eq : (fun x => f x) = fun x => g x from fun x => congrFun eq x
  refine h.equalizer f.continuous g.continuous (funext fun A => ?_)
  obtain ⟨X, hX, ht, _⟩ := hc.approx (U := U) he A.property
  exact tendsto_nhds_unique (((f.continuous.tendsto _).comp ht).congr fun n =>
    (hX n).2) ((g.continuous.tendsto _).comp ht)

/-- Equality of vectors follows from their matrix elements on the core. -/
theorem ext_inner {x y : E}
    (he : ∀ X, SmoothFamily h h' X → ⟪X 0 Ω, x⟫_ℂ = ⟪X 0 Ω, y⟫_ℂ) : x = y := by
  have eq : innerSL ℂ x = innerSL ℂ y := by
    apply hc.equalizer
    intro X hX
    change ⟪x, X 0 Ω⟫_ℂ = ⟪y, X 0 Ω⟫_ℂ
    rw [← inner_conj_symm (𝕜 := ℂ) x (X 0 Ω), he X hX, inner_conj_symm]
  exact ext_inner_right ℂ fun v => DFunLike.congr_fun eq v

/-- Commutation on the smooth vacuum orbit extends to all of the algebra.
No graph approximant is applied directly to a limiting non-vacuum vector. -/
theorem commutant {B : E →L[ℂ] E}
    (hb : ∀ X, SmoothFamily h h' X → B (X 0 Ω) = X 0 (B Ω)) : B ∈ M.commutant := by
  let U : Submodule ℂ (E →L[ℂ] E) := {
    carrier := {X | B (X Ω) = X (B Ω)}
    zero_mem' := by simp
    add_mem' := by
      intro X Y hX hY
      exact (map_add B _ _).trans (congrArg₂ (· + ·) hX hY)
    smul_mem' := by
      intro c X hX
      exact (map_smul B c _).trans (congrArg (c • ·) hX) }
  have hv (A : E →L[ℂ] E) (hA : A ∈ M) : B (A Ω) = A (B Ω) := by
    obtain ⟨X, hX, ht, ht'⟩ := hc.approx (U := U) hb hA
    have h₁ := (B.continuous.tendsto _).comp ht
    apply ext_inner_right ℂ
    suffices eq : (fun z => ⟪B (A Ω), z⟫_ℂ) = fun z => ⟪A (B Ω), z⟫_ℂ
      from fun z => congrFun eq z
    refine h'.equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) (funext fun Z => ?_)
    have h₂ := commutant_orbit_limit (star_mem hA) (X := fun i => star (X i))
      (fun i => star_mem (hX i).1) ht' Z
    change ⟪B (A Ω), Z.val Ω⟫_ℂ = ⟪A (B Ω), Z.val Ω⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right A]
    refine tendsto_nhds_unique ((h₁.inner tendsto_const_nhds).congr fun i => ?_)
      (tendsto_const_nhds.inner h₂)
    change ⟪B (X i Ω), Z.val Ω⟫_ℂ = ⟪B Ω, star (X i) (Z.val Ω)⟫_ℂ
    rw [show B (X i Ω) = X i (B Ω) from (hX i).2,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro A hA
  apply ContinuousLinearMap.ext
  suffices eq : (fun x => A (B x)) = fun x => B (A x) from fun x => congrFun eq x
  refine h.equalizer (A.continuous.comp B.continuous)
    (B.continuous.comp A.continuous) (funext fun Y => ?_)
  change A (B (Y.val Ω)) = B (A (Y.val Ω))
  rw [hv _ Y.property]
  exact (hv _ (mul_mem hA Y.property)).symm

end SmoothCore
end UniqueCFT.Modular
end
