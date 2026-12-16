module

public import UniqueCFT.Analysis.Rigidity.Gradient.Length
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Algebra.CharP.Algebra

/-! For every nonzero nonunit of a Noetherian domain there is a
discrete valuation ring containing the domain in which the element
remains a nonunit. A coefficient field embeds in the residue field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open IsLocalRing

variable {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
theorem local_dimension (p : Ideal A) [p.IsPrime] (hp : p.height ≤ 1) :
    Ring.DimensionLEOne (Localization.AtPrime p) := by
  let D := Localization.AtPrime p
  have hm : (maximalIdeal D).height ≤ 1 := by
    have he : (maximalIdeal D).height = p.height :=
      WithBot.coe_injective (IsLocalRing.maximalIdeal_height_eq_ringKrullDim.trans
        (IsLocalization.AtPrime.ringKrullDim_eq_height p D))
    exact he.le.trans hp
  constructor
  intro q hq hq'
  have he : q = maximalIdeal D := by
    refine (le_maximalIdeal hq'.ne_top).eq_of_not_lt fun hl => ?_
    have h := (Ideal.height_le_iff (p := maximalIdeal D) (n := 1)).mp (by rw [Nat.cast_one]; exact hm) q hq' hl
    rw [Nat.cast_one,Order.lt_one_iff,Ideal.height_eq_zero_iff_eq_bot] at h
    exact hq h
  rw [he]
  infer_instance

theorem local_dvr [IsLocalRing A] [Ring.DimensionLEOne A]
    (x : A) (hx : x ≠ 0) (hn : ¬ IsUnit x) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (f : A →+* B), Function.Injective f ∧ ¬ IsUnit (f x) := by
  let K := FractionRing A
  let B := integralClosure A K
  have : IsDedekindDomain B := normalization_dedekind A K
  have hi : Function.Injective (algebraMap A B) := by
    intro y z h
    exact IsFractionRing.injective A K (congrArg (fun b : B => (b:K)) h)
  obtain ⟨Q,hQ,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (maximalIdeal A)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  have hm : algebraMap A B x ∈ Q := by
    change x ∈ Q.under A
    rw [he,mem_maximalIdeal,mem_nonunits_iff]
    exact hn
  have hq : Q ≠ ⊥ := Q.ne_bot_iff.mpr ⟨_,hm,(map_ne_zero_iff _ hi).mpr hx⟩
  have hd := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    B hq (Localization.AtPrime Q)
  let f := (algebraMap B (Localization.AtPrime Q)).comp (algebraMap A B)
  exact ⟨Localization.AtPrime Q,inferInstance,inferInstance,hd,f,
    (IsLocalization.injective (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors).comp hi,
    fun hu => (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q
      (algebraMap A B x)).mp hu hm⟩

theorem exists_dvr_map (x : A) (hx : x ≠ 0) (hn : ¬ IsUnit x) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (f : A →+* B), Function.Injective f ∧ ¬ IsUnit (f x) := by
  obtain ⟨p,hp⟩ := (Ideal.span {x}).nonempty_minimalPrimes (by simpa)
  have := hp.isPrime
  have := local_dimension p (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp)
  let D := Localization.AtPrime p
  have hi := IsLocalization.injective D p.primeCompl_le_nonZeroDivisors
  have hm : ¬ IsUnit (algebraMap A D x) := fun hu =>
    (IsLocalization.AtPrime.isUnit_to_map_iff D p x).mp hu
      ((Ideal.span_singleton_le_iff_mem p).mp hp.le)
  obtain ⟨B,b,hB,hd,g,hg,hg'⟩ := local_dvr _ ((map_ne_zero_iff _ hi).mpr hx) hm
  exact ⟨B,b,hB,hd,g.comp (algebraMap A D),hg.comp hi,hg'⟩

theorem exists_injective_dvr (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra ℂ A] (x : A) (hx : x ≠ 0) (hn : ¬ IsUnit x) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (_ : CharZero (ResidueField B)) (f : A →+* B), Function.Injective f ∧ ¬ IsUnit (f x) := by
  obtain ⟨B,b,hB,hd,f,hf,hu⟩ := exists_dvr_map x hx hn
  let g := (residue B).comp (f.comp (algebraMap ℂ A))
  exact ⟨B,b,hB,hd,charZero_of_injective_ringHom g.injective,f,hf,hu⟩

theorem exists_dvr (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra ℂ A] (x : A) (hx : x ≠ 0) (hn : ¬ IsUnit x) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (_ : CharZero (ResidueField B)) (f : A →+* B), f x ≠ 0 ∧ ¬ IsUnit (f x) := by
  obtain ⟨B,b,hB,hd,hc,f,hf,hu⟩ := exists_injective_dvr A x hx hn
  exact ⟨B,b,hB,hd,hc,f,(map_ne_zero_iff _ hf).mpr hx,hu⟩

end UniqueCFT.Rigidity.Gradient
end
