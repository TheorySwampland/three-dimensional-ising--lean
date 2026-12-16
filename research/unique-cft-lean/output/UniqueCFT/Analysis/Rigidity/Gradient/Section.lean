module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Localization.FractionRing

/-! Lift the residue field of a characteristic zero discrete
valuation ring through each nilpotent quotient. The lift fixes a
prescribed subring on which reduction is injective. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open IsLocalRing
open scoped nonZeroDivisors Classical

private theorem smooth_field (L K : Type) [Field L] [Field K] [Algebra L K] [CharZero K] :
    Algebra.FormallySmooth L K := by
  obtain ⟨ι,v,hv⟩ := exists_isTranscendenceBasis' L K
  have := hv.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hv.1

private theorem split_surjection {L A K : Type} [Field L] [CommRing A] [Field K]
    [CharZero K] (i : L →+* A) (g : A →+* K) (hg : Function.Surjective g)
    (hn : IsNilpotent (RingHom.ker g)) :
    ∃ s : K →+* A, (∀ x, g (s x) = x) ∧ ∀ c, s (g (i c)) = i c := by
  let _ := i.toAlgebra
  let _ := (g.comp i).toAlgebra
  let f : A →ₐ[L] K := { __ := g, commutes' := fun _ => rfl }
  have := smooth_field L K
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) f hg hn
  refine ⟨s.toRingHom,?_,fun c => s.commutes c⟩
  exact fun x => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id L K) f hg hn x

private theorem split_subring {S A K : Type} [CommRing S] [IsDomain S] [CommRing A] [Field K]
    [CharZero K] (u : S →+* A) (hu : ∀ x, x ≠ 0 → IsUnit (u x))
    (g : A →+* K) (hg : Function.Surjective g) (hn : IsNilpotent (RingHom.ker g)) :
    ∃ s : K →+* A, (∀ x, g (s x) = x) ∧ ∀ c, s (g (u c)) = u c := by
  have hd (x : S⁰) : IsUnit (u x) := hu x (nonZeroDivisors.ne_zero x.property)
  let i : FractionRing S →+* A := IsLocalization.lift hd
  obtain ⟨s,hs,he⟩ := split_surjection i g hg hn
  refine ⟨s,hs,fun c => ?_⟩
  have hi : i (algebraMap S (FractionRing S) c) = u c := IsLocalization.lift_eq hd c
  rw [←hi,he]

abbrev Slice (B : Type) [CommRing B] [IsLocalRing B] (n : ℕ) :=
  B ⧸ maximalIdeal B ^ (n+1)

variable {B : Type} [CommRing B] [IsLocalRing B]

def reduce (B : Type) [CommRing B] [IsLocalRing B] (n : ℕ) :
    Slice B n →+* ResidueField B :=
  Ideal.Quotient.lift _ (residue B) fun _ hb =>
    (residue_eq_zero_iff _).mpr (Ideal.pow_le_self (Nat.succ_ne_zero n) hb)

theorem reduce_mk (n : ℕ) (b : B) :
    reduce B n (Ideal.Quotient.mk _ b) = residue B b := rfl

theorem reduce_surjective (B : Type) [CommRing B] [IsLocalRing B] (n : ℕ) :
    Function.Surjective (reduce B n) := by
  intro x
  obtain ⟨y,rfl⟩ := residue_surjective x
  exact ⟨Ideal.Quotient.mk _ y,rfl⟩

theorem reduce_nil (B : Type) [CommRing B] [IsLocalRing B] (n : ℕ) :
    IsNilpotent (RingHom.ker (reduce B n)) := by
  have he : RingHom.ker (residue B) = maximalIdeal B :=
    Ideal.ext fun x => residue_eq_zero_iff x
  have hk : maximalIdeal B^(n+1) ≤ RingHom.ker (residue B) :=
    by rw [he]; exact Ideal.pow_le_self (Nat.succ_ne_zero n)
  have ht : RingHom.ker (reduce B n) = Ideal.map
      (Ideal.Quotient.mk (maximalIdeal B^(n+1))) (RingHom.ker (residue B)) :=
    Ideal.ker_quotient_lift (residue B) hk
  refine ⟨n+1,?_⟩
  change (RingHom.ker (reduce B n))^(n+1) = ⊥
  rw [ht,he,←Ideal.map_pow,Ideal.map_eq_bot_iff_le_ker,
    Ideal.mk_ker]

variable [IsDomain B] [CharZero (ResidueField B)]

theorem coefficient_section (S : Subring B) (h : Set.InjOn (residue B) S) (n : ℕ) :
    ∃ s : ResidueField B →+* Slice B n,
      (∀ b, b ∈ S → s (residue B b) = Ideal.Quotient.mk _ b) ∧
      ∀ x, ∃ y : B, residue B y = x ∧ Ideal.Quotient.mk _ y = s x := by
  let u : S →+* Slice B n := (Ideal.Quotient.mk _).comp S.subtype
  have hu (x : S) (hx : x ≠ 0) : IsUnit (u x) := by
    refine IsUnit.map (Ideal.Quotient.mk _) ((residue_ne_zero_iff_isUnit x.val).mp ?_)
    intro hz
    exact hx (Subtype.ext (h x.property S.zero_mem (hz.trans (map_zero _).symm)))
  obtain ⟨s,hs,he⟩ := split_subring u hu (reduce B n) (reduce_surjective B n) (reduce_nil B n)
  refine ⟨s,fun b hb => he ⟨b,hb⟩,fun x => ?_⟩
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (s x)
  exact ⟨y,(congrArg (reduce B n) hy).trans (hs x),hy⟩

end UniqueCFT.Rigidity.Gradient
end
