module

public import UniqueCFT.Conformal.Spectrum.ReflectionTube
public import OSReconstruction.Adapter.Euclidean
public import OSReconstruction.Adapter.Wightman
import OSReconstruction.Wightman.Reconstruction.Main

/-! The geometrical wedge reflection for an arbitrary scalar Wightman
family. OS reality and a proper rotation give the reflected Wick
pairing. Uniqueness then identifies the real boundary distributions.
No reality assumption on individual Schwinger functions is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WickRotationReconstruction MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ}

def rotation : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1,-1,1]

theorem rotation_orthogonal : rotation.transpose * rotation = 1 := by
  rw [rotation, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  have he : (fun i : Fin 3 => ![-1,-1,1] i * (![-1,-1,1] : Fin 3 → ℝ) i) = 1 := by
    ext i
    fin_cases i <;> norm_num
  rw [he]
  exact Matrix.diagonal_one

theorem rotation_det : rotation.det = 1 := by
  rw [rotation, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

theorem rotation_time (x : Point 2) :
    signed timeSign (rotation.mulVec x) = signed spaceSign x := by
  ext i
  fin_cases i <;> simp [signed_apply,timeSign,spaceSign,rotation,Matrix.mulVec_diagonal]

variable (E : OS 2 E2.InteriorPositiveTime E4.Schwartz)

theorem os_reality (f : ZeroTest 2 n) :
    E.S n f = conj (E.S n (flat spaceSign f)) := by
  have he : conj (E.S n f) = E.S n (flat timeSign f) := by
    apply E.E0_reality
    intro x
    change conj (f.val (joint timeSign n x)) = _
    have ht : joint timeSign n x = QFTInfra.OsterwalderSchraderAxiom.timeReflectionN 2 x :=
      funext fun i => signed_time (x i)
    rw [ht]
  have hr : E.S n (flat timeSign f) = E.S n (flat spaceSign f) := by
    refine E.E1_rotation_invariant n rotation rotation_orthogonal rotation_det _ _ ?_
    intro x
    change conj (f.val (joint spaceSign _ x)) =
      conj (f.val (joint timeSign _ (fun i => rotation.mulVec (x i))))
    exact congrArg (fun y => conj (f.val y)) (funext fun i => (rotation_time (x i)).symm)
  rw [← hr, ← he, starRingEnd_self_apply]

theorem wick_conjugate {W : NPointFamily 2} (hp : IsWickPair E.S W) :
    IsWickPair E.S (fun k f => conj (W k (conjugateTest realSign f))) := by
  intro k
  obtain ⟨F,hF,hb,hw⟩ := hp k
  refine ⟨kernel F,kernel_holomorphic hF,kernel_boundary hb,?_⟩
  intro f
  rw [os_reality E f, hw]
  simp only [kernel,signed_wick]
  exact (reflected_integral spaceSign f.val (fun x => F (wickRotate x))).symm

theorem wightman_conjugate (R : WightmanFamily 2) (f : Test 2 n) :
    R.W n (conjugateTest realSign f) = conj (R.W n f) := by
  obtain ⟨A,_,hp⟩ := OSReconstruction.r_to_e_specification (toWightman R)
  have h₁ : IsWickPair (ofOS A).S R.W := (pair_iff _ _).mpr hp
  have h₂ := (pair_iff _ _).mp (wick_conjugate (ofOS A) h₁)
  have he := OSReconstruction.wickRotationPair_unique hp h₂
  have h₃ : R.W n f = conj (R.W n (conjugateTest realSign f)) :=
    congrFun (congrFun he n) f
  rw [h₃, starRingEnd_self_apply]

theorem moment_reflection (R : WightmanFamily 2) (u : List (Letter 2)) :
    moment R.W (u.map reflectionTest) = conj (moment R.W u) := by
  rw [moment_map R.W u reflectionTest (conjugateTest realSign (tensor u)) ?_]
  · exact wightman_conjugate R _
  · intro x
    simp only [conjugateTest_apply,tensor_apply,map_prod,Complex.conj_ofReal,
      reflectionTest_apply,joint_apply,signed_real]

end UniqueCFT.GNS.Spectrum.Edge
end
