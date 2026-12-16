module

public import UniqueCFT.Analysis.Rigidity.Arc.IdealLength
public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

/-! Every finite list in an overring modulo a scalar lifts into the
image of a single ideal of the base domain. The ideal consists of the
numerators that can occur with the chosen common denominator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing Module LinearMap
open scoped nonZeroDivisors

variable {A K : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A]
    [Field K] [Algebra A K] [IsFractionRing A K] (B : Subalgebra A K) {a : A}

theorem capture_finite (ha : a ≠ 0)
    {ι : Type} [Finite ι] (v : ι → B ⧸ Ideal.span {algebraMap A B a}) :
    ∃ P : Submodule A (B ⧸ Ideal.span {algebraMap A B a}),
      (∀ i, v i ∈ P) ∧ Module.length A P ≤ Ring.ord A a := by
  let J := Ideal.span {algebraMap A B a}
  choose w hw using fun i => J.mkQ_surjective (v i)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ (fun i => (w i : K))
  let t := algebraMap A K d.val
  have ht : t ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  let f : A →ₗ[A] K := (LinearMap.mul A K t⁻¹).comp (Algebra.linearMap A K)
  let I : Ideal A := B.toSubmodule.comap f
  have hI : I ≠ ⊥ := by
    have hd' : d.val ∈ I := by
      change t⁻¹ * t ∈ B
      rw [inv_mul_cancel₀ ht]
      exact B.one_mem
    intro he
    rw [he] at hd'
    exact (nonZeroDivisors.ne_zero d.property) hd'
  let m : I →ₗ[A] B := (f.comp I.subtype).codRestrict B.toSubmodule (fun x => x.property)
  let g := (J.mkQ.restrictScalars A).comp m
  refine ⟨g.range,?_,ideal_multiple_length I hI ha g ?_⟩
  · intro i
    obtain ⟨x,hx⟩ := hd i
    have he : f x = (w i : K) := by
      rw [Algebra.smul_def] at hx
      change algebraMap A K x = t * (w i : K) at hx
      change t⁻¹ * algebraMap A K x = _
      rw [hx,inv_mul_cancel_left₀ ht]
    have hx' : x ∈ I := by
      change f x ∈ B
      rw [he]
      exact (w i).property
    have hm : m ⟨x,hx'⟩ = w i := Subtype.ext he
    refine ⟨⟨x,hx'⟩,?_⟩
    change J.mkQ (m ⟨x,hx'⟩) = v i
    rw [hm,hw]
  intro y
  change J.mkQ (m (a • y)) = 0
  rw [map_smul]
  exact (Submodule.Quotient.mk_eq_zero J).mpr
    (Ideal.mem_span_singleton.mpr ⟨m y,Algebra.smul_def _ _⟩)

variable [Algebra ℂ A] [IsLocalRing A] [Algebra ℂ K] [IsScalarTower ℂ A K]

theorem independent_card_le
    (hr : ∀ x : A, ∃ c : ℂ, x - algebraMap ℂ A c ∈ maximalIdeal A)
    (ha : a ≠ 0) {n : ℕ} {v : Fin n → B ⧸ Ideal.span {algebraMap A B a}}
    (hv : LinearIndependent ℂ v) :
    n ≤ finrank ℂ (A ⧸ Ideal.span {a}) := by
  obtain ⟨P,hv',hP⟩ := capture_finite B ha v
  have : Module.Finite ℂ P :=
    finite_complex _ hr (ne_top_of_le_ne_top
      (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha)) hP)
  have : Module.Finite ℂ (A ⧸ Ideal.span {a}) := finite_base hr ha
  have hi : LinearIndependent ℂ (fun i => (⟨v i,hv' i⟩ : P)) :=
    LinearIndependent.of_comp (P.subtype.restrictScalars ℂ) hv
  have hn := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hn
  rw [Ring.ord,← length_complex P hr,← length_complex _ hr,
    Module.length_eq_finrank,Module.length_eq_finrank] at hP
  exact hn.trans (by exact_mod_cast hP)

private theorem finite_of_bound (V : Type) [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (hb : ∀ {m : ℕ} {w : Fin m → V}, LinearIndependent ℂ w → m ≤ n) :
    Module.Finite ℂ V := by
  let b := Module.Free.chooseBasis ℂ V
  rcases finite_or_infinite (Module.Free.ChooseBasisIndex ℂ V) with h|h
  · exact Module.Finite.of_basis b
  let e : Fin (n+1) → Module.Free.ChooseBasisIndex ℂ V :=
    fun i => Infinite.natEmbedding _ i.val
  have hi : Function.Injective e :=
    (Infinite.natEmbedding _).injective.comp Fin.val_injective
  exact (Nat.not_succ_le_self _ (hb (b.linearIndependent.comp e hi))).elim

theorem finite_quotient
    (hr : ∀ x : A, ∃ c : ℂ, x - algebraMap ℂ A c ∈ maximalIdeal A)
    (B : Subalgebra A K) (ha : a ≠ 0) :
    Module.Finite ℂ (B ⧸ Ideal.span {algebraMap A B a}) :=
  finite_of_bound _ (fun hv => independent_card_le B hr ha hv)

theorem finrank_quotient_le
    (hr : ∀ x : A, ∃ c : ℂ, x - algebraMap ℂ A c ∈ maximalIdeal A)
    (B : Subalgebra A K) (ha : a ≠ 0) :
    finrank ℂ (B ⧸ Ideal.span {algebraMap A B a}) ≤ finrank ℂ (A ⧸ Ideal.span {a}) := by
  have := finite_quotient hr B ha
  exact independent_card_le B hr ha (Module.finBasis ℂ _).linearIndependent

end UniqueCFT.Rigidity.Arc
end
