module

public import NonzeroQFT.OSSymmetry

/-! Reflection and conjugation for the Osterwalder–Schrader reality axiom. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- Pointwise complex conjugation on the joint Schwartz space. -/
def conjugateTest (n : ℕ) : Test 2 n →L[ℝ] Test 2 n :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp] theorem conjugateTest_apply {n : ℕ} (t : Test 2 n) (x : Config 2 n) :
    conjugateTest n t x = starRingEnd ℂ (t x) := rfl

private theorem conjugateTest_smul {n : ℕ} (c : ℂ) (t : Test 2 n) :
    conjugateTest n (c • t) = starRingEnd ℂ c • conjugateTest n t := by
  ext x
  simp only [conjugateTest_apply, smul_apply, smul_eq_mul, map_mul]

private def conjugateDistribution {n : ℕ} (A : Test 2 n →L[ℂ] ℂ) :
    Test 2 n →L[ℂ] ℂ where
  toFun t := starRingEnd ℂ (A (conjugateTest n t))
  map_add' t u := by rw [map_add, map_add, map_add]
  map_smul' c t := by
    rw [conjugateTest_smul, map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply]
    rfl
  cont := Complex.continuous_conj.comp (A.continuous.comp (conjugateTest n).continuous)

/-- A continuous joint distribution representing real field moments commutes with complex
conjugation under Schwartz tensor density. -/
theorem RepresentsFieldMoments.conjugate {μ : FieldLaw} {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) (hdense : SchwartzTensorDensity) (n : ℕ)
    (t : Test 2 n) : starRingEnd ℂ (M n t) = M n (conjugateTest n t) := by
  have heq : M n = conjugateDistribution (M n) := by
    apply eq_of_eqOn_realTensors hdense
    intro f u hu
    have hconj : conjugateTest n u = u := by
      ext x
      simp [conjugateTest_apply, hu x]
    change M n u = starRingEnd ℂ (M n (conjugateTest n u))
    rw [hconj, hM.apply_realTensor hu]
    simp
  have ht : M n t = starRingEnd ℂ (M n (conjugateTest n t)) :=
    DFunLike.congr_fun heq t
  rw [ht, starRingEnd_self_apply]

private def reflectionMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then -1 else 1)

private theorem reflectionMatrix_orthogonal :
    reflectionMatrix.transpose * reflectionMatrix = 1 := by
  rw [reflectionMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [hi]

private theorem reflectionMatrix_mulVec (x : Point 2) :
    reflectionMatrix.mulVec x = timeReflection 2 x := by
  funext i
  rw [reflectionMatrix, Matrix.mulVec_diagonal]
  by_cases hi : i = 0
  · subst i
    simp [timeReflection]
  · simp [timeReflection, hi]

/-- Euclidean invariance and commutation with conjugation imply E0 reality on the OS test
space. -/
theorem os_reality_of_conjugation {M : MomentDistribution} (hInv : IsEuclideanInvariant M)
    (hconj : ∀ (n : ℕ) (t : Test 2 n), starRingEnd ℂ (M n t) = M n (conjugateTest n t))
    (n : ℕ) (f g : ZeroTest 2 n)
    (h : ∀ x, g.val x = starRingEnd ℂ (f.val (timeReflectionN 2 x))) :
    starRingEnd ℂ (M n f.val) = M n g.val := by
  rw [hconj]
  symm
  apply hInv n reflectionMatrix 0 reflectionMatrix_orthogonal
  intro x
  simp only [conjugateTest_apply, reflectionMatrix_mulVec, add_zero]
  exact h x

/-- Reflection and conjugation give E0 reality for the restriction of real, Euclidean-invariant
field moments to the OS test space. -/
theorem RepresentsFieldMoments.os_reality {μ : FieldLaw} {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) (hInv : IsEuclideanInvariant M)
    (hdense : SchwartzTensorDensity) (n : ℕ) (f g : ZeroTest 2 n)
    (h : ∀ x, g.val x = starRingEnd ℂ (f.val (timeReflectionN 2 x))) :
    starRingEnd ℂ (M n f.val) = M n g.val :=
  os_reality_of_conjugation hInv (hM.conjugate hdense) n f g h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
