module

public import NonzeroQFT.EuclideanProduct
import NonzeroQFT.OSSymmetry
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Compact joint rotation identities determine all joint and mixed moments. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- Continuity extends a proper rotation identity from compactly supported
Schwartz tests to the entire joint test space. -/
theorem jointRotation_of_compactRotation {M : MomentDistribution}
    (hrot : ∀ n (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1),
      Q.det = 1 → ∀ F : Test 2 n, HasCompactSupport (F : Config 2 n → ℂ) →
        M n (rotationTestCLM Q hQ F) = M n F)
    (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hdet : Q.det = 1)
    (F : Test 2 n) : M n (rotationTestCLM Q hQ F) = M n F := by
  let R := rotationTestCLM (n := n) Q hQ
  exact SchwartzMap.dense_hasCompactSupport.induction
    (P := fun G : Test 2 n => M n (R G) = M n G) (hrot n Q hQ hdet)
    (isClosed_eq ((M n).continuous.comp R.continuous) (M n).continuous) F

/-- Proper rotations on compact joint tests preserve the mixed moments of the
field law represented by those joint distributions. -/
theorem properRotationMoments_of_compactRotation {μ : FieldLaw} {M : MomentDistribution}
    (hm : RepresentsFieldMoments μ M)
    (hrot : ∀ n (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1),
      Q.det = 1 → ∀ F : Test 2 n, HasCompactSupport (F : Config 2 n → ℂ) →
        M n (rotationTestCLM Q hQ F) = M n F) :
    ProperRotationMoments μ := by
  intro n Q hQ hdet f _
  obtain ⟨_, t, ht, hMt⟩ := hm n f
  let g : Fin n → RealTest := fun i => rotationRealTestCLM Q hQ (f i)
  have hgt : IsRealTensor g (rotationTestCLM Q hQ t) :=
    fun x => ht (fun i => Q.mulVec (x i))
  apply Complex.ofReal_injective
  change (mixedMoment μ g : ℂ) = (mixedMoment μ f : ℂ)
  rw [← hm.apply_realTensor hgt, ← hMt]
  exact jointRotation_of_compactRotation hrot n Q hQ hdet t

end ConstructiveQFT.Model.Ising3D.ScalingLimit
