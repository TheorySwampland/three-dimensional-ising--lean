module

public import UniqueCFT.Analysis.Rigidity.Arc.Local
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! A uniformizer identifies the successive quotients of a DVR
with the truncated polynomial algebras over its coefficient field.
Only finite division steps are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing Polynomial

variable {F B : Type} [Field F] [CommRing B] [Algebra F B] [IsDomain B]
    [IsDiscreteValuationRing B] {π : B}

namespace Uniformizer

omit [IsDiscreteValuationRing B] [IsDomain B] in
theorem constant_zero (hπ : Irreducible π) (p : F[X]) (hd : π ∣ aeval π p) :
    p.coeff 0 = 0 := by
  have hp : X ∣ p - C (p.coeff 0) :=
    X_dvd_iff.mpr (by rw [coeff_sub,coeff_C_zero,sub_self])
  have he := map_dvd (aeval π) hp
  rw [aeval_X,map_sub,aeval_C] at he
  have hc := dvd_sub hd he
  rw [sub_sub_cancel] at hc
  by_contra hn
  exact hπ.not_isUnit (isUnit_of_dvd_unit hc ((isUnit_iff_ne_zero.mpr hn).map _))

omit [IsDiscreteValuationRing B] in
theorem polynomial_order (hπ : Irreducible π) (r : ℕ) (p : F[X]) (h : π^r ∣ aeval π p) :
    X^r ∣ p := by
  induction r generalizing p with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ r ih =>
    obtain ⟨q,rfl⟩ := X_dvd_iff.mpr
      (constant_zero hπ p ((dvd_pow_self _ (Nat.succ_ne_zero r)).trans h))
    rw [pow_succ',map_mul,aeval_X,mul_dvd_mul_iff_left hπ.ne_zero] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih q h)

theorem approximation (hr : ∀ x : B, ∃ c : F, x - algebraMap F B c ∈ maximalIdeal B)
    (hπ : Irreducible π) (r : ℕ) (x : B) : ∃ p : F[X], π^r ∣ x - aeval π p := by
  induction r generalizing x with
  | zero => exact ⟨0,by rw [pow_zero]; exact one_dvd _⟩
  | succ r ih =>
    obtain ⟨c,hc⟩ := hr x
    rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at hc
    obtain ⟨y,hy⟩ := hc
    obtain ⟨p,hp⟩ := ih y
    refine ⟨C c + X*p,?_⟩
    rw [map_add,aeval_C,map_mul,aeval_X,←sub_sub,hy,←mul_sub,pow_succ']
    exact mul_dvd_mul_left _ hp

abbrev Slice (B : Type) [CommRing B] [IsLocalRing B] (n : ℕ) :=
  B ⧸ (maximalIdeal B)^(n+1)

def hom (F : Type) [Field F] [Algebra F B] (hπ : Irreducible π) (n : ℕ) :
    Jet F n →ₐ[F] Slice B n :=
  Jet.lift n ((Ideal.Quotient.mkₐ F _).comp (aeval π)) (by
    rw [AlgHom.comp_apply,aeval_X_pow]
    change Ideal.Quotient.mk ((maximalIdeal B)^(n+1)) (π^(n+1)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,hπ.maximalIdeal_eq,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton])

theorem hom_mk (hπ : Irreducible π) (n : ℕ) (p : F[X]) :
    hom F hπ n (Jet.mk n p) =
      Ideal.Quotient.mk ((maximalIdeal B)^(n+1)) (aeval π p) := rfl

theorem bijective (hr : ∀ x : B, ∃ c : F, x - algebraMap F B c ∈ maximalIdeal B)
    (hπ : Irreducible π) (n : ℕ) : Function.Bijective (hom F hπ n) := by
  constructor
  · intro a b
    obtain ⟨p,rfl⟩ := Jet.mk_surjective _ a
    obtain ⟨q,rfl⟩ := Jet.mk_surjective _ b
    rw [hom_mk,hom_mk,Ideal.Quotient.eq,hπ.maximalIdeal_eq,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton,←map_sub,Jet.mk_eq_iff]
    exact polynomial_order hπ (n+1) _
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p,hp⟩ := approximation hr hπ (n+1) x
  refine ⟨Jet.mk n p,Eq.symm ?_⟩
  rw [hom_mk,Ideal.Quotient.eq,hπ.maximalIdeal_eq,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact hp

def equiv (hr : ∀ x : B, ∃ c : F, x - algebraMap F B c ∈ maximalIdeal B)
    (hπ : Irreducible π) (n : ℕ) : Slice B n ≃ₐ[F] Jet F n :=
  (AlgEquiv.ofBijective (hom F hπ n) (bijective hr hπ n)).symm

def toJet (hr : ∀ x : B, ∃ c : F, x - algebraMap F B c ∈ maximalIdeal B)
    (hπ : Irreducible π) (n : ℕ) : B →ₐ[F] Jet F n :=
  (equiv hr hπ n).toAlgHom.comp (Ideal.Quotient.mkₐ F _)

theorem toJet_surjective (hr : ∀ x : B, ∃ c : F, x - algebraMap F B c ∈ maximalIdeal B)
    (hπ : Irreducible π) (n : ℕ) : Function.Surjective (toJet hr hπ n) :=
  (equiv hr hπ n).surjective.comp Ideal.Quotient.mk_surjective

theorem local_toJet (hr : ∀ x : B, ∃ c : F, x - algebraMap F B c ∈ maximalIdeal B)
    (hπ : Irreducible π) (n : ℕ) : IsLocalHom (toJet hr hπ n) :=
  ⟨(IsLocalHom.of_surjective (toJet hr hπ n).toRingHom (toJet_surjective hr hπ n)).map_nonunit⟩

theorem toJet_zero (hr : ∀ x : B, ∃ c : F, x - algebraMap F B c ∈ maximalIdeal B)
    (hπ : Irreducible π) (n : ℕ) (x : B) : toJet hr hπ n x = 0 ↔ π^(n+1) ∣ x := by
  change equiv hr hπ n (Ideal.Quotient.mk ((maximalIdeal B)^(n+1)) x) = 0 ↔ _
  rw [map_eq_zero_iff _ (equiv hr hπ n).injective,Ideal.Quotient.eq_zero_iff_mem,
    hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

end Uniformizer
end UniqueCFT.Rigidity.Arc
end
