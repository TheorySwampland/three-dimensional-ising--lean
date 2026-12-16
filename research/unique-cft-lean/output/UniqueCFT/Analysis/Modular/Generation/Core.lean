module

public import UniqueCFT.Analysis.Modular.Algebra
import Mathlib.Tactic.Module

/-! A single graph approximation by operators in the intersection suffices
to prove membership. On the dense commutant orbit we have pointwise
convergence for the operators and their adjoints. Moving one operator
across the inner product avoids any uniform norm hypothesis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Complex ClosedSubmodule
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω : E} {A : E →L[ℂ] E}

theorem commutant_orbit_limit {ι : Type*} {l : Filter ι} {X : ι → E →L[ℂ] E}
    (hA : A ∈ M) (hX : ∀ i, X i ∈ M)
    (ht : Tendsto (fun i => X i Ω) l (𝓝 (A Ω))) (Y : M.commutant) :
    Tendsto (fun i => X i (Y.val Ω)) l (𝓝 (A (Y.val Ω))) := by
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp Y.property
  rw [← mul_apply_eq_comp, hc _ hA, mul_apply_eq_comp]
  exact ((Y.val.continuous.tendsto _).comp ht).congr fun i =>
    DFunLike.congr_fun (hc _ (hX i)).symm Ω

/-- Graph convergence at the vacuum detects algebra membership, for
arbitrary nets from the intersection. Only the commutant of the ambient
algebra is required to act cyclically. -/
theorem membership_of_graph_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    (h : Cyclic M.commutant Ω) (hA : A ∈ M) {X : ι → E →L[ℂ] E}
    (hX : ∀ i, X i ∈ M ∧ X i ∈ N)
    (ht : Tendsto (fun i => X i Ω) l (𝓝 (A Ω)))
    (ht' : Tendsto (fun i => star (X i) Ω) l (𝓝 (star A Ω))) : A ∈ N := by
  rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro B hB
  apply ContinuousLinearMap.ext
  suffices eq : (fun x => B (A x)) = fun x => A (B x) from fun x => congrFun eq x
  refine h.equalizer (B.continuous.comp A.continuous)
    (A.continuous.comp B.continuous) (funext fun Y => ?_)
  have h₁ := (B.continuous.tendsto _).comp (commutant_orbit_limit hA (fun i => (hX i).1) ht Y)
  apply ext_inner_right ℂ
  suffices eq : (fun z => ⟪B (A (Y.val Ω)), z⟫_ℂ) =
      fun z => ⟪A (B (Y.val Ω)), z⟫_ℂ from fun z => congrFun eq z
  refine h.equalizer (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id) (funext fun Z => ?_)
  have h₂ := commutant_orbit_limit (star_mem hA) (X := fun i => star (X i))
    (fun i => star_mem (hX i).1) ht' Z
  change ⟪B (A (Y.val Ω)), Z.val Ω⟫_ℂ = ⟪A (B (Y.val Ω)), Z.val Ω⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right A]
  refine tendsto_nhds_unique ((h₁.inner tendsto_const_nhds).congr fun i => ?_)
    (tendsto_const_nhds.inner h₂)
  change ⟪B (X i (Y.val Ω)), Z.val Ω⟫_ℂ = ⟪B (Y.val Ω), star (X i) (Z.val Ω)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← mul_apply_eq_comp, ← VonNeumannAlgebra.mem_commutant_iff.mp hB _ (hX i).2,
    mul_apply_eq_comp]

theorem membership_of_graph_approx (h : Cyclic M.commutant Ω) (hA : A ∈ M)
    (hcore : ∃ X : ℕ → E →L[ℂ] E, (∀ n, X n ∈ M ∧ X n ∈ N) ∧
      Tendsto (fun n => X n Ω) atTop (𝓝 (A Ω)) ∧
      Tendsto (fun n => star (X n) Ω) atTop (𝓝 (star A Ω))) : A ∈ N := by
  obtain ⟨X, hX, ht, ht'⟩ := hcore
  exact membership_of_graph_tendsto h hA hX ht ht'

theorem inclusion_of_graph_approx (h : Cyclic M.commutant Ω)
    (hcore : ∀ A ∈ M, ∃ X : ℕ → E →L[ℂ] E, (∀ n, X n ∈ M ∧ X n ∈ N) ∧
      Tendsto (fun n => X n Ω) atTop (𝓝 (A Ω)) ∧
      Tendsto (fun n => star (X n) Ω) atTop (𝓝 (star A Ω))) : M ≤ N :=
  fun A hA => membership_of_graph_approx h hA (hcore A hA)

/-- Recombine real and imaginary approximants from a common linear
space with opposite signs for the adjoint. -/
theorem graph_approx_of_real {U : Submodule ℂ (E →L[ℂ] E)}
    (hcore : ∀ x ∈ localSpace M Ω, ∃ A : ℕ → E →L[ℂ] E,
      (∀ n, A n ∈ M ∧ A n ∈ U ∧ IsSelfAdjoint (A n)) ∧
      Tendsto (fun n => A n Ω) atTop (𝓝 x)) {T : E →L[ℂ] E} (hT : T ∈ M) :
    ∃ X : ℕ → E →L[ℂ] E, (∀ n, X n ∈ M ∧ X n ∈ U) ∧
      Tendsto (fun n => X n Ω) atTop (𝓝 (T Ω)) ∧
      Tendsto (fun n => star (X n) Ω) atTop (𝓝 (star T Ω)) := by
  obtain ⟨hu, hv⟩ := split_vacuum hT Ω
  obtain ⟨v, hvm, he⟩ := mem_mulI_iff.mp hv
  obtain ⟨A, hA, ht⟩ := hcore _ hu
  obtain ⟨B, hB, hs⟩ := hcore _ hvm
  have hi := hs.const_smul I
  rw [← he] at hi
  let Z (n : ℕ) := (1/2 : ℂ) • (A n + I • B n)
  refine ⟨Z, fun n => ⟨M.toStarSubalgebra.smul_mem (add_mem (hA n).1
    (M.toStarSubalgebra.smul_mem (hB n).1 _)) _, U.smul_mem _
      (add_mem (hA n).2.1 (U.smul_mem _ (hB n).2.1))⟩, ?_, ?_⟩
  · have hl := (ht.add hi).const_smul (1/2 : ℂ)
    rw [show (1/2 : ℂ) • (T Ω + star T Ω + (T Ω - star T Ω)) = T Ω by module] at hl
    exact hl
  · have hl := (ht.sub hi).const_smul (1/2 : ℂ)
    rw [show (1/2 : ℂ) • (T Ω + star T Ω - (T Ω - star T Ω)) = star T Ω by module] at hl
    refine hl.congr fun n => ?_
    simp only [Z, star_smul, star_add, (hA n).2.2.star_eq, (hB n).2.2.star_eq,
      star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_I,
      neg_smul, smul_apply, add_apply, neg_apply, sub_eq_add_neg]

/-- Self-adjoint vacuum approximants suffice to detect inclusion. -/
theorem inclusion_of_real_approx (h : Cyclic M.commutant Ω)
    (hcore : ∀ x ∈ localSpace M Ω, ∃ A : ℕ → E →L[ℂ] E,
      (∀ n, A n ∈ M ∧ A n ∈ N ∧ IsSelfAdjoint (A n)) ∧
      Tendsto (fun n => A n Ω) atTop (𝓝 x)) : M ≤ N := by
  apply inclusion_of_graph_approx h
  intro T hT
  exact graph_approx_of_real (U := N.toStarSubalgebra.toSubalgebra.toSubmodule) hcore hT

end UniqueCFT.Modular
end
