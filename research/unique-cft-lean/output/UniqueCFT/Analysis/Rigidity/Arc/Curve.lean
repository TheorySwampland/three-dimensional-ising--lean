module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! Reducing a local domain to a curve through its closed point.
A prime maximal among those avoiding the chosen function leaves a
quotient in which every nonzero prime contains that function. Prime
avoidance and Krull's principal ideal theorem give the dimension bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing

variable {D : Type} [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D] {h : D}

private theorem dimension_of_common (hh : h ≠ 0) (hn : ¬ IsUnit h)
    (hc : ∀ P : Ideal D, P.IsPrime → P ≠ ⊥ → h ∈ P) : Ring.DimensionLEOne D := by
  let I := Ideal.span ({h} : Set D)
  have hi : I ≤ maximalIdeal D := (Ideal.span_singleton_le_iff_mem _).mpr hn
  have hl : 1 ≤ I.height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hh)
  have hm : maximalIdeal D ∈ I.minimalPrimes := by
    refine (Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite
      (Ideal.finite_minimalPrimes_of_isNoetherianRing D I) ⊥ ⊥
      (fun _ hp _ _ => hp.isPrime) bot_ne_top bot_ne_top).mp ?_
    intro x hx
    by_cases he : x = 0
    · obtain ⟨P,hP,_⟩ := Ideal.exists_minimalPrimes_le hi
      exact Set.mem_biUnion hP (he.symm ▸ P.zero_mem)
    obtain ⟨P,hP,_⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    have hp : P.IsPrime := hP.isPrime
    have hxP := (Ideal.span_singleton_le_iff_mem _).mp hP.le
    have hne : P ≠ ⊥ := by
      intro heq
      rw [heq,Ideal.mem_bot] at hxP
      exact he hxP
    have hIP : I ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr (hc P hp hne)
    have ht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP
    exact Set.mem_biUnion (Ideal.mem_minimalPrimes_of_height_le hIP (ht.trans hl)) hxP
  constructor
  intro P hP hp
  have hIP : I ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr (hc P hp hP)
  have hPm := le_maximalIdeal hp.ne_top
  rw [le_antisymm hPm (hm.2 ⟨hp,hIP⟩ hPm)]
  infer_instance

/-- The quotient still has residue field ℂ and the distinguished
function remains nonzero in its maximal ideal. -/
theorem curve [Algebra ℂ D]
    (hr : ∀ x : D, ∃ c : ℂ, x - algebraMap ℂ D c ∈ maximalIdeal D)
    (hh : h ≠ 0) (hn : ¬ IsUnit h) :
    ∃ (I : Ideal D) (_ : I.IsPrime) (_ : IsLocalRing (D ⧸ I)),
      Ring.DimensionLEOne (D ⧸ I) ∧ IsLocalHom (Ideal.Quotient.mk I) ∧
      Ideal.Quotient.mk I h ≠ 0 ∧ ¬ IsUnit (Ideal.Quotient.mk I h) ∧
      ∀ x : D ⧸ I, ∃ c : ℂ, x - algebraMap ℂ (D ⧸ I) c ∈ maximalIdeal (D ⧸ I) := by
  obtain ⟨I,⟨hi,he⟩,hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian D D) {J : Ideal D | J.IsPrime ∧ h ∉ J}
      ⟨⊥,inferInstance,fun hz => hh (Ideal.mem_bot.mp hz)⟩
  let f := Ideal.Quotient.mk I
  have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hl := IsLocalRing.of_surjective' f hs
  have hf := IsLocalHom.of_surjective f hs
  have hu : ¬ IsUnit (f h) := fun e => hn (isUnit_of_map_unit f h e)
  have hz : f h ≠ 0 := fun e => he (Ideal.Quotient.eq_zero_iff_mem.mp e)
  refine ⟨I,hi,hl,dimension_of_common hz hu ?_,hf,hz,hu,?_⟩
  · intro P hp hP
    by_contra hbad
    have hle : I ≤ P.comap f := Ideal.mk_ker.symm.le.trans (Ideal.ker_le_comap f)
    apply hmax (P.comap f) ⟨hp.comap f,hbad⟩
    refine hle.lt_of_not_ge fun hr => hP ?_
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨x,rfl⟩ := hs x
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hr (Ideal.mem_comap.mpr hx)))
  intro x
  obtain ⟨x,rfl⟩ := hs x
  obtain ⟨c,hc⟩ := hr x
  refine ⟨c,?_⟩
  have he := map_nonunit f _ hc
  rw [map_sub] at he
  exact he

end UniqueCFT.Rigidity.Arc
end
