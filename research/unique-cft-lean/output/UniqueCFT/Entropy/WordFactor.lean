module

public import UniqueCFT.Entropy.WordTrial
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Linarith

/-!
# A finite-side vector for the product reference

If the left vacuum orbit is finite-dimensional, choose an orthonormal
basis of vectors `Xᵢ Ω` in that orbit. The single tensor
`∑ᵢ Xᵢ Ω ⊗ Xᵢ* Ω` represents the joint vacuum functional on all the
product-reference test vectors. Its squared norm bounds the variational
supremum uniformly down to parameter zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {Ω : H} {t : ℝ}

/-- A unital finite matrix factor on the chosen Hilbert space. -/
def Factor (F : VonNeumannAlgebra H) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ Nonempty (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] F.toStarSubalgebra)

theorem Factor.finiteDimensional (h : Factor A) :
    FiniteDimensional ℂ A.toStarSubalgebra := by
  obtain ⟨n, _, ⟨e⟩⟩ := h
  exact e.toAlgEquiv.toLinearEquiv.finiteDimensional

def orbitMap (A : VonNeumannAlgebra H) (Ω : H) : A.toStarSubalgebra →ₗ[ℂ] H where
  toFun x := x.val Ω
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Factor.orbit_finite (h : Factor A) (Ω : H) :
    FiniteDimensional ℂ (orbitMap A Ω).range := by
  let := h.finiteDimensional
  exact (orbitMap A Ω).finiteDimensional_range

omit [CompleteSpace H] in
private theorem orbit_expansion {E : Submodule ℂ H} {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ E) (v : E) (y : H) :
    inner ℂ v.val y = ∑ i, inner ℂ v.val (e i).val * inner ℂ (e i).val y := by
  have he := congrArg (fun z : E => z.val) (e.sum_repr v)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at he
  calc
    _ = inner ℂ (∑ i, (e.repr v) i • (e i).val) y := congrArg (fun z => inner ℂ z y) he.symm
    _ = _ := by
      simp only [sum_inner, inner_smul_left, OrthonormalBasis.repr_apply_apply, inner_conj_symm]
      rfl

private theorem star_left (a : H →L[ℂ] H) (x y : H) :
    inner ℂ ((star a) x) y = inner ℂ x (a y) :=
  ContinuousLinearMap.adjoint_inner_left a y x

private theorem commute_coeff (hab : Apart A B)
    {a b : H →L[ℂ] H} (ha : a ∈ A) (hb : b ∈ B) (Ω : H) :
    inner ℂ (a Ω) (b Ω) = inner ℂ ((star b) Ω) ((star a) Ω) := by
  have he := VonNeumannAlgebra.mem_commutant_iff.mp (hab (star_mem ha)) b hb
  rw [star_left, ← mul_apply_eq_comp, he, mul_apply_eq_comp]
  exact (ContinuousLinearMap.adjoint_inner_right a Ω (b Ω)).symm

/-- A single witness works against every commuting right algebra. -/
theorem exists_reference_vector (Ω : H) (A : VonNeumannAlgebra H)
    [FiniteDimensional ℂ (orbitMap A Ω).range] :
    ∃ ξ : H ⊗[ℂ] H, ∀ {B : VonNeumannAlgebra H}, Apart A B → ∀ u : Trial A B,
      inner ℂ Ω (u.joint Ω) = inner ℂ (u.reference Ω) ξ := by
  let E := (orbitMap A Ω).range
  let e := stdOrthonormalBasis ℂ E
  have hex : ∀ i, ∃ a : A.toStarSubalgebra, a.val Ω = (e i).val :=
    fun i => (e i).property
  choose a ha using hex
  refine ⟨∑ i, (e i).val ⊗ₜ[ℂ] (star (a i).val) Ω, ?_⟩
  intro B hab u
  rw [Trial.joint, Trial.reference, inner_sum, sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  let v : E := ⟨(star (u.left j)) Ω,
    ⟨⟨star (u.left j), star_mem (u.mem_left j)⟩, rfl⟩⟩
  rw [← star_left (u.left j), inner_sum]
  refine (orbit_expansion e v (u.right j Ω)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [TensorProduct.inner_tmul]
  have hi := commute_coeff hab (show (a i).val ∈ A from (a i).property)
    (u.mem_right j) Ω
  rw [ha i] at hi
  rw [hi]

theorem uniform_resolvent_bound (Ω : H) (A : VonNeumannAlgebra H)
    [FiniteDimensional ℂ (orbitMap A Ω).range] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {B : VonNeumannAlgebra H}, Apart A B → ∀ t : ℝ, 0 < t →
      resolvent Ω A B t ≤ K := by
  obtain ⟨ξ, hξ⟩ := exists_reference_vector Ω A
  refine ⟨‖ξ‖ ^ 2, sq_nonneg _, ?_⟩
  intro B hab t ht
  apply ciSup_le
  intro u
  rw [Trial.objective, hξ hab u]
  have he := (Complex.re_le_norm _).trans (norm_inner_le_norm (u.reference Ω) ξ)
  nlinarith only [he, mul_nonneg ht.le (sq_nonneg ‖u.joint Ω‖),
    sq_nonneg (‖u.reference Ω‖ - ‖ξ‖)]

end UniqueCFT.Entropy.PulseWord.Algebra
end
