module

public import UniqueCFT.Entropy.WordFactor

/-!
# Transport by a conjugation

The statements here are elementary consequences of the action of an
antiunitary involution. The existence of a modular conjugation realizing
a specified commutant is a separate input.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

/-- A conjugate-linear isometric involution reversing the inner product. -/
structure Conjugation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  act : H ≃ₗᵢ⋆[ℂ] H
  twice : ∀ x, act (act x) = x
  inner_eq : ∀ x y, inner ℂ (act x) (act y) = inner ℂ y x

namespace Conjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : Conjugation H) (a b : H →L[ℂ] H)

def push (a : H →L[ℂ] H) : H →L[ℂ] H :=
  (J.act.toContinuousLinearEquiv.toContinuousLinearMap.comp a).comp
    J.act.toContinuousLinearEquiv.toContinuousLinearMap

theorem push_apply (x : H) : J.push a x = J.act (a (J.act x)) := rfl

@[simp] theorem push_twice : J.push (J.push a) = a := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [push_apply, twice]

@[simp] theorem push_one : J.push 1 = 1 := by
  apply ContinuousLinearMap.ext
  exact fun x => J.twice x

theorem push_add : J.push (a + b) = J.push a + J.push b := by
  apply ContinuousLinearMap.ext
  intro x
  exact J.act.map_add (a (J.act x)) (b (J.act x))

theorem push_mul : J.push (a * b) = J.push a * J.push b := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [push_apply, mul_apply_eq_comp, twice]

theorem push_smul (z : ℂ) : J.push (z • a) = (starRingEnd ℂ) z • J.push a := by
  apply ContinuousLinearMap.ext
  exact fun x => J.act.map_smulₛₗ z (a (J.act x))

theorem push_commute {a b : H →L[ℂ] H} (h : a * b = b * a) :
    J.push a * J.push b = J.push b * J.push a := by
  rw [← push_mul, h, push_mul]

theorem push_norm_le : ‖J.push a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro x
  simpa only [push_apply, J.act.norm_map] using a.le_opNorm (J.act x)

variable [CompleteSpace H]

theorem push_star : J.push (star a) = star (J.push a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  obtain ⟨v, rfl⟩ := J.act.surjective x
  obtain ⟨w, rfl⟩ := J.act.surjective y
  rw [ContinuousLinearMap.star_eq_adjoint (J.push a), ContinuousLinearMap.adjoint_inner_left]
  simp only [push_apply, twice, inner_eq]
  exact ContinuousLinearMap.adjoint_inner_right a w v

/-- The conjugate algebra, realized on the original Hilbert space. -/
def image (A : VonNeumannAlgebra H) : VonNeumannAlgebra H where
  carrier := {a | J.push a ∈ A}
  mul_mem' := by
    intro a b ha hb
    change J.push (a*b) ∈ A
    rw [push_mul]
    exact mul_mem ha hb
  add_mem' := by
    intro a b ha hb
    change J.push (a+b) ∈ A
    rw [push_add]
    exact add_mem ha hb
  algebraMap_mem' z := by
    change J.push (algebraMap ℂ (H →L[ℂ] H) z) ∈ A
    rw [Algebra.algebraMap_eq_smul_one, push_smul, push_one]
    exact A.toStarSubalgebra.smul_mem (one_mem _) _
  star_mem' := by
    intro a ha
    change J.push (star a) ∈ A
    rw [push_star]
    exact star_mem ha
  centralizer_centralizer' := by
    refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
    intro x hx
    change J.push x ∈ A
    rw [← A.commutant_commutant]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro y hy
    have e : J.push y * x = x * J.push y := by
      apply hx
      intro z hz
      have he := VonNeumannAlgebra.mem_commutant_iff.mp hy (J.push z) hz
      simpa only [push_twice] using J.push_commute he
    simpa only [push_twice] using J.push_commute e

theorem mem_image {A : VonNeumannAlgebra H} {a : H →L[ℂ] H} :
    a ∈ J.image A ↔ J.push a ∈ A := Iff.rfl

theorem push_mem_image {A : VonNeumannAlgebra H} {a : H →L[ℂ] H} (ha : a ∈ A) :
    J.push a ∈ J.image A := by
  rwa [mem_image, push_twice]

theorem image_mono {A B : VonNeumannAlgebra H} (h : A ≤ B) : J.image A ≤ J.image B :=
  fun _ hx => h hx

theorem image_twice (A : VonNeumannAlgebra H) : J.image (J.image A) = A := by
  ext x
  rw [mem_image, mem_image, push_twice]

end Conjugation
end UniqueCFT.Entropy.PulseWord.Algebra
end
