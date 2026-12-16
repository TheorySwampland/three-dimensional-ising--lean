module

public import UniqueCFT.Analysis.Rigidity.Arc.Denominator
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Submodule

/-! A closed point over the origin at which all coordinates fᵢ/h
vanish. Its local ring remains a domain with the original residue
field, and h is a nonzero nonunit there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing

variable {R : Type} [CommRing R] {ι : Type} {f : ι → R} {h : R}

namespace Chart

variable {K : Type} [Field K] [Algebra R K]

theorem lift_base {F : Type} [Field F] (j : domain K f h →+* F)
    (hz : ∀ i, j (coord K f h i) = 0) (x : K) (hx : x ∈ domain K f h) :
    ∃ a : R, j (algebraMap R _ a) = j ⟨x,hx⟩ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨0,by rw [map_zero,map_zero]; exact (hz i).symm⟩
  | algebraMap a => exact ⟨a,rfl⟩
  | add x y hx hy px py =>
    obtain ⟨a,ha⟩ := px
    obtain ⟨b,hb⟩ := py
    exact ⟨a+b,by rw [map_add,map_add,ha,hb,← map_add]; rfl⟩
  | mul x y hx hy px py =>
    obtain ⟨a,ha⟩ := px
    obtain ⟨b,hb⟩ := py
    exact ⟨a*b,by rw [map_mul,map_mul,ha,hb,← map_mul]; rfl⟩

theorem surjective (M : Ideal (domain K f h)) [M.IsMaximal] (hm : center K f h ≤ M) :
    Function.Surjective ((residue (Localization.AtPrime M)).comp
      ((algebraMap _ (Localization.AtPrime M)).comp (algebraMap R (domain K f h)))) := by
  intro x
  obtain ⟨u,rfl⟩ := M.algebraMap_residueField_surjective x
  have hz (i : ι) : algebraMap _ M.ResidueField (coord K f h i) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (hm (Ideal.subset_span (Set.mem_range_self i)))
  obtain ⟨a,ha⟩ := lift_base _ hz u u.property
  refine ⟨a,?_⟩
  rw [IsScalarTower.algebraMap_eq (domain K f h) (Localization.AtPrime M)
    M.ResidueField] at ha
  exact ha

theorem coordinate_eq (hh : algebraMap R K h ≠ 0) (i : ι) :
    algebraMap R (domain K f h) (f i) =
      algebraMap R (domain K f h) h * coord K f h i := by
  apply Subtype.ext
  change algebraMap R K (f i) = algebraMap R K h * ratio K f h i
  rw [ratio,mul_div_cancel₀ _ hh]

end Chart

variable {k : Type} [Field k] [Algebra k R] [IsLocalRing R]

/-- The coefficient field maps onto the residue field. -/
def Residual (k : Type) (A : Type) [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] : Prop :=
  ∀ x : A, ∃ c : k, x - algebraMap k A c ∈ maximalIdeal A

/-- Every component has an extra factor in the maximal ideal. -/
def Smaller {A : Type} [CommRing A] [IsLocalRing A] (f : ι → A) (h : A) : Prop :=
  ∀ i, ∃ y ∈ maximalIdeal A, f i = h*y

theorem Smaller.map {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {f : ι → A} {h : A} (hs : Smaller f h) (φ : A →+* B) [IsLocalHom φ] :
    Smaller (φ ∘ f) (φ h) := by
  intro i
  obtain ⟨y,hy,he⟩ := hs i
  exact ⟨φ y,map_nonunit _ _ hy,by rw [Function.comp_apply,he,map_mul]⟩

theorem local_of_surjective {A : Type} [CommRing A] [IsLocalRing A] (φ : R →+* A)
    (hs : Function.Surjective ((residue A).comp φ)) : IsLocalHom φ := by
  constructor
  intro a ha
  by_contra hn
  have hm : a ∈ RingHom.ker ((residue A).comp φ) := (ker_eq_maximalIdeal _ hs).symm ▸
    (show a ∈ maximalIdeal R from hn)
  exact (residue_ne_zero_iff_isUnit _).mpr ha hm

theorem Residual.transfer {A : Type} [CommRing A] [IsLocalRing A] [Algebra k A]
    (hr : Residual k R) (φ : R →ₐ[k] A) [IsLocalHom φ]
    (hs : Function.Surjective ((residue A).comp φ.toRingHom)) :
    Residual k A := by
  intro x
  obtain ⟨a,ha⟩ := hs (residue A x)
  obtain ⟨c,hc⟩ := hr a
  have hm : φ (a - algebraMap k R c) ∈ maximalIdeal A :=
    fun e => hc (isUnit_of_map_unit φ _ e)
  rw [← residue_eq_zero_iff,map_sub,φ.commutes,map_sub,sub_eq_zero] at hm
  refine ⟨c,?_⟩
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,← hm]
  exact ha.symm

theorem bad_chart [IsNoetherianRing R] [IsDomain R] [Finite ι] (hr : Residual k R)
    (hh : h ≠ 0) (hn : ¬ IsUnit h) (hd : ¬ Dependent f h) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : IsDomain B)
      (_ : IsLocalRing B) (_ : IsNoetherianRing B) (φ : R →ₐ[k] B),
      IsLocalHom φ ∧ Residual k B ∧ φ h ≠ 0 ∧ ¬ IsUnit (φ h) ∧ Smaller (φ ∘ f) (φ h) := by
  let K := FractionRing R
  let D := Chart.domain K f h
  have : IsNoetherianRing D := Chart.noetherian
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal _ (Chart.proper (K := K) hh hd)
  let B := Localization.AtPrime M
  let u := algebraMap R D
  let v := algebraMap D B
  let g := v.comp u
  let : Algebra k B := (g.comp (algebraMap k R)).toAlgebra
  let φ : R →ₐ[k] B := { g with commutes' := fun _ => rfl }
  have hs : Function.Surjective ((residue B).comp φ.toRingHom) := Chart.surjective M hm
  have hl : IsLocalHom φ := ⟨fun a ha =>
    have := local_of_surjective φ.toRingHom hs
    isUnit_of_map_unit φ.toRingHom a ha⟩
  have hi := IsFractionRing.injective R K
  have hz : algebraMap R K h ≠ 0 := fun e => hh (hi (e.trans (map_zero _).symm))
  have hv : Function.Injective v := IsLocalization.injective B M.primeCompl_le_nonZeroDivisors
  have he : φ h ≠ 0 := by
    intro he
    have h₀ : u h = 0 := hv (he.trans (map_zero v).symm)
    exact hz (congrArg (fun x : D => (x : K)) h₀)
  refine ⟨B,_,_,IsLocalization.isDomain_of_atPrime B M,_,
    IsLocalization.isNoetherianRing M.primeCompl B (Chart.noetherian (K := K)),φ,hl,
    hr.transfer φ hs,he,
    fun e => hn (isUnit_of_map_unit φ _ e),?_⟩
  intro i
  refine ⟨v (Chart.coord K f h i),?_,?_⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B M _).mpr
      (hm (Ideal.subset_span (Set.mem_range_self i)))
  change v (algebraMap R D (f i)) = v (algebraMap R D h) * _
  rw [Chart.coordinate_eq hz,map_mul]

end UniqueCFT.Rigidity.Arc
end
