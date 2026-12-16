module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp

/-! Finite quotients at nonzero elements of the ground ring imply
that every ideal of its integral closure is finitely generated.
Integrality supplies the dimension bound independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra ℂ B]

theorem finite_normalization [Algebra.IsIntegral A B]
    (hf : ∀ a : A, a ≠ 0 → Module.Finite ℂ (B ⧸ Ideal.span {algebraMap A B a})) :
    IsNoetherianRing B := by
  refine (isNoetherianRing_iff_ideal_fg B).mpr fun I => ?_
  by_cases hi : I = ⊥
  · rw [hi]
    exact Submodule.fg_bot
  obtain ⟨a,ha,hn⟩ := (I.under A).ne_bot_iff.mp (Ideal.IsIntegral.under_ne_bot A hi)
  let J := Ideal.span ({algebraMap A B a} : Set B)
  have hj : J ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr ha
  have : Module.Finite ℂ (B ⧸ J) := hf a hn
  have he : IsNoetherian B (B ⧸ J) := isNoetherian_of_tower ℂ inferInstance
  apply Submodule.fg_of_fg_map_of_fg_inf_ker (Submodule.mkQ J)
  · exact he.noetherian _
  rw [Submodule.ker_mkQ,inf_eq_right.mpr hj]
  exact Submodule.fg_span_singleton _

theorem normalized_dedekind (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Ring.DimensionLEOne A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra ℂ K] [IsScalarTower ℂ A K]
    (hf : ∀ a : A, a ≠ 0 → Module.Finite ℂ
      (integralClosure A K ⧸ Ideal.span {algebraMap A (integralClosure A K) a})) :
    IsDedekindDomain (integralClosure A K) := by
  have : IsNoetherianRing (integralClosure A K) := finite_normalization hf
  have : IsIntegrallyClosed (integralClosure A K) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension K
  exact { (inferInstance : IsNoetherianRing (integralClosure A K)),
    (inferInstance : Ring.DimensionLEOne (integralClosure A K)),
    (inferInstance : IsIntegrallyClosed (integralClosure A K)) with }

end UniqueCFT.Rigidity.Arc
end
