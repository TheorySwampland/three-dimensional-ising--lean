module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finite lengths on a one-dimensional local domain over the complex
numbers. The length of an ideal modulo a nonzero multiple is bounded by
the order of the multiplier. The bound is independent of the ideal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open IsLocalRing Module LinearMap
open scoped Pointwise

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    {V : Type} [AddCommGroup V] [Module A V]

theorem residue_onto
    (hr : ∀ x : A, ∃ c : ℂ, x - algebraMap ℂ A c ∈ maximalIdeal A) :
    Function.Surjective (algebraMap ℂ (ResidueField A)) := by
  intro x
  obtain ⟨y,rfl⟩ := residue_surjective x
  obtain ⟨c,hc⟩ := hr y
  have he := (residue_eq_zero_iff _).mpr hc
  rw [map_sub,sub_eq_zero] at he
  refine ⟨c,?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ A (ResidueField A)]
  exact he.symm

theorem length_complex (V : Type) [AddCommGroup V] [Module A V] [Module ℂ V]
    [IsScalarTower ℂ A V]
    (hr : ∀ x : A, ∃ c : ℂ, x - algebraMap ℂ A c ∈ maximalIdeal A) :
    Module.length ℂ V = Module.length A V := by
  have h : Function.Surjective (algebraMap ℂ (ResidueField ℂ)) := residue_surjective
  rw [IsLocalRing.length_restrictScalars ℂ A V,← Module.length_eq_of_surjective h,
    Module.length_eq_of_surjective (residue_onto hr),Module.length_eq_one (ResidueField A) (ResidueField A),mul_one]

theorem finite_complex (V : Type) [AddCommGroup V] [Module A V] [Module ℂ V]
    [IsScalarTower ℂ A V]
    (hr : ∀ x : A, ∃ c : ℂ, x - algebraMap ℂ A c ∈ maximalIdeal A)
    (hv : Module.length A V ≠ ⊤) : Module.Finite ℂ V := by
  rw [← length_complex V hr,Module.length_ne_top_iff,
    isFiniteLength_iff_isNoetherian_isArtinian] at hv
  exact @IsNoetherian.finite ℂ V _ _ _ hv.1

variable [IsNoetherianRing A] [IsDomain A] [Ring.DimensionLEOne A] {a : A}

omit [Algebra ℂ A] [IsLocalRing A] in
theorem ideal_multiple_length (I : Ideal A) (hn : I ≠ ⊥) (ha : a ≠ 0)
    (g : I →ₗ[A] V) (hg : ∀ x : I, g (a • x) = 0) :
    Module.length A (LinearMap.range g) ≤ Ring.ord A a := by
  obtain ⟨d,hd,hd'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hdi : Ideal.span {d} ≤ I := I.span_singleton_le_iff_mem.mpr hd
  have hI : Module.length A (A ⧸ I) ≠ ⊤ :=
    ne_top_of_le_ne_top (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hd'))
      (Module.length_le_of_surjective (Submodule.factor hdi) (Submodule.factor_surjective _))
  let f : I →ₗ[A] A ⧸ (a • I) := (a • I).mkQ.comp I.subtype
  have hker : ker f ≤ ker g := by
    intro x hx
    have hx' : (x : A) ∈ a • I := Submodule.Quotient.mk_eq_zero _ |>.mp hx
    obtain ⟨y,hy,he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx'
    have he' : a • (⟨y,hy⟩ : I) = x := Subtype.ext he
    rw [← he']
    exact hg _
  have hle : Module.length A (LinearMap.range g) ≤ Module.length A (LinearMap.range f) := by
    rw [← g.quotKerEquivRange.length_eq,← f.quotKerEquivRange.length_eq]
    exact Module.length_le_of_surjective _ (Submodule.factor_surjective hker)
  let q := Submodule.factor (Submodule.smul_le_self_of_tower a I)
  have hk : LinearMap.range f ≤ ker q := by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr x.2
  refine hle.trans ((Module.length_le_of_injective (Submodule.inclusion hk)
    (Submodule.inclusion_injective _)).trans ?_)
  have h₁ := Module.length_eq_add_of_exact (ker q).subtype q
    (Submodule.subtype_injective _) (Submodule.factor_surjective _)
    (LinearMap.exact_subtype_ker_map q)
  have h₂ := Module.length_eq_add_of_exact (Ideal.mulQuot a I) (Ideal.quotOfMul a I)
    (Ideal.mulQuot_injective I (mem_nonZeroDivisors_of_ne_zero ha))
    (Ideal.quotOfMul_surjective I) (Ideal.exact_mulQuot_quotOfMul I)
  apply (ENat.add_le_add_iff_right hI).mp
  rw [← h₁,h₂,add_comm]
  exact le_rfl

theorem finite_base
    (hr : ∀ x : A, ∃ c : ℂ, x - algebraMap ℂ A c ∈ maximalIdeal A)
    (ha : a ≠ 0) : Module.Finite ℂ (A ⧸ Ideal.span {a}) :=
  finite_complex _ hr (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha))

end UniqueCFT.Rigidity.Arc
end
