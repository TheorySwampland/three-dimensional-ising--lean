module

public import NonzeroQFT.RegularityDensity
public import NonzeroQFT.RegularityDirectionBasis
public import NonzeroQFT.RegularityNativeCut
public import NonzeroQFT.RegularityPairBasis
public import NonzeroQFT.RegularityTwoPointFrame
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! A basis of native cut directions at every separated two-point configuration. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Set Filter
open scoped Classical Topology NNReal

/-- Common translations and three independent native cuts form a full basis of
uniformly holomorphic directions at every separated pair. -/
theorem IsProbeTangent.exists_localMomentDirection_twoPoint_basis
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (x : Config 2 2) (hx : Function.Injective x) :
    ∃ E : ((Fin 3 ⊕ Fin 3) → ℝ) ≃L[ℝ] Config 2 2,
      ∀ p : Fin 3 ⊕ Fin 3, HasLocalMomentDirection μ x (E (Pi.single p 1)) := by
  obtain ⟨m, v, hlin, hsep⟩ := exists_ordered_native_normals (hx.ne (by decide : (0 : Fin 2) ≠ 1))
  let b : Module.Basis (Fin 3) ℝ (Point 2) :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by simp [Module.finrank_fintype_fun_eq_card])
  let D : (Fin 3 → ℝ) ≃L[ℝ] Point 2 := b.equivFun.symm.toContinuousLinearEquiv
  have hDv (i : Fin 3) : D (Pi.single i 1) = v i := by
    change b.equivFun.symm (Pi.single i 1) = v i
    rw [Basis.equivFun_symm_single]
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) i
  let E := pairIncrementEquiv D (fun _ => true)
  refine ⟨E, fun p => ?_⟩
  rcases p with i | i
  · have heq : E (Pi.single (.inl i) 1) = fun _ => Pi.single i 1 :=
      funext (pairIncrementEquiv_single_inl D (fun _ => true) i)
    rw [heq]
    exact ht.hasLocalMomentDirection_translation x hx (Pi.single i 1)
  · obtain ⟨a, ha, hb⟩ := exists_between (hsep i).2.2
    let S : Set (Fin 2) := {1}
    have hleft : ∀ j ∉ S, (m i).level (x j) < a := by
      rw [Fin.forall_fin_two]
      exact ⟨fun _ => ha, fun h => (h (by simp [S])).elim⟩
    have hright : ∀ j ∈ S, a < (m i).level (x j) := by
      rw [Fin.forall_fin_two]
      refine ⟨fun h => ?_, fun _ => hb⟩
      simp [S] at h
    have heq : E (Pi.single (.inr i) 1) =
        fun j => @ite (Point 2) (j ∈ S) (Classical.propDecidable _) (v i) 0 := by
      funext j
      revert j
      rw [Fin.forall_fin_two]
      constructor
      · simpa [S, E] using pairIncrementEquiv_single_inr_zero D (fun _ => true) i
      · simpa [S, E, hDv i] using pairIncrementEquiv_single_inr_one D (fun _ => true) i
    rw [heq]
    exact ht.hasLocalMomentDirection_mirror_cut x hx (m i) (hsep i).1 (hsep i).2.1
      S a hleft hright

/-- The density is locally Lipschitz at every separated pair, and the full
positive-radius family converges there to the canonical representative. -/
theorem IsProbeTangent.exists_mollifiedDensity_twoPoint_lipschitzOnWith
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (x : Config 2 2) (hx : Function.Injective x) :
    ∃ U : Set (Config 2 2), IsOpen U ∧ x ∈ U ∧ ∃ K : ℝ≥0,
      LipschitzOnWith K (mollifiedDensity μ 2) U ∧
      ∀ y ∈ U, Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ y r r.2) atBot
        (𝓝 (mollifiedDensity μ 2 y)) := by
  obtain ⟨E, hE⟩ := ht.exists_localMomentDirection_twoPoint_basis x hx
  obtain ⟨U, hU, hxU, R, hR, K, hK⟩ :=
    exists_mollifiedMoment_lipschitzOnWith_of_basis μ x E (fun p => (hE p).oscillation)
  obtain ⟨M, hM, repr⟩ := ht.exists_separatedJointRepresentation
  obtain ⟨ρ, hρ, hac⟩ := repr 2
  exact ⟨U, hU, hxU, K, hρ.mollifiedDensity_lipschitzOnWith hM hac hU hR (fun _ => hK)⟩

/-- Mollification converges at every separated two-point configuration, including pairs
aligned with a coordinate axis. -/
theorem IsProbeTangent.tendsto_mollifiedMoment_twoPoint
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {x : Config 2 2} (hx : Function.Injective x) :
    Tendsto (fun r : Ioi (0 : ℝ) => mollifiedMoment μ x r r.2) atBot
      (𝓝 (mollifiedDensity μ 2 x)) := by
  obtain ⟨_, _, hxU, _, _, h⟩ := ht.exists_mollifiedDensity_twoPoint_lipschitzOnWith x hx
  exact h x hxU

/-- The canonical two-point density is real analytic at every separated pair. -/
theorem IsProbeTangent.analyticAt_mollifiedDensity_twoPoint
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {x : Config 2 2} (hx : Function.Injective x) :
    AnalyticAt ℝ (mollifiedDensity μ 2) x := by
  obtain ⟨E, hE⟩ := ht.exists_localMomentDirection_twoPoint_basis x hx
  exact (ht.mollifiedDensity_of_direction_basis x E hE).1

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
