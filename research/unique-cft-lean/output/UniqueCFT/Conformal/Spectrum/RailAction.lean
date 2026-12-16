module

public import UniqueCFT.Conformal.Spectrum.RailParity
public import UniqueCFT.Conformal.Spectrum.Covariance
public import UniqueCFT.Field.Spectrum.Gram
public import UniqueCFT.Geometry.Pulse.RailFrame
import Mathlib.Tactic.Ring

/-! The spatial parity of the Schwinger family acts unitarily on the
reconstructed field. In null coordinates it exchanges and negates
the two vertical coordinates of the magnetic net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.RailParity

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory UniqueCFT.Geometry Geometry.Pulse Edge

def letter : RealTest ≃ RealTest where
  toFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (signed spaceSign)
  invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (signed spaceSign)
  left_inv f := SchwartzMap.ext fun x => congrArg f (signed_twice spaceSign x)
  right_inv f := SchwartzMap.ext fun x => congrArg f (signed_twice spaceSign x)

theorem letter_apply (f : RealTest) (x : Point 2) :
    letter f x = f (signed spaceSign x) := rfl

variable {μ : FieldLaw} {R : WightmanFamily 2} (hR : IsWightmanReconstruction μ R)

include hR in
theorem preserves : (family R).Preserves letter := by
  intro u
  change moment R.W (u.map letter) = moment R.W u
  apply Eq.trans (moment_map _ u letter (test (tensor u)) ?_)
  · exact wightman hR _
  · intro x
    simp only [test_apply,tensor_apply,joint_apply,letter_apply]

def unitary : Wedge.Motion (space R) :=
  LinearIsometryEquiv.ofSurjective (preserves hR).action
    ((Wick.total_words R).surjective _ fun u => by
      refine ⟨vector R (u.map letter.symm), ?_⟩
      change (preserves hR).action ((family R).vector _) = _
      rw [(preserves hR).action_vector,List.map_map]
      simp [vector])

theorem relabel : Relabel R (unitary hR) letter := (preserves hR).action_vector

theorem vacuum_fixed : unitary hR (vacuum R) = vacuum R := relabel hR []

theorem physical_image (S : Set (Point 2)) :
    Wedge.conjugate (unitary hR) (localAlg R S) = localAlg R (signed spaceSign '' S) := by
  apply (relabel hR).localAlg
  intro f
  apply supported_precompose (signed spaceSign).toHomeomorph
  intro x
  rw [letter_apply]
  apply congrArg f
  apply (signed spaceSign).injective
  rw [signed_twice]
  exact ((signed spaceSign).apply_symm_apply x).symm

theorem null_signed (x : Point 2) :
    Diamond.nullFrame (signed spaceSign x) = railFrame 0 (Diamond.nullFrame x) := by
  ext <;> simp [Diamond.nullFrame,Wedge.ofSpaceTime,signed_apply,spaceSign,railFrame] <;> ring

theorem image (S : Set Wedge.Point) :
    Wedge.conjugate (unitary hR) (localAlg R (Diamond.nullFrame ⁻¹' S)) =
      localAlg R (Diamond.nullFrame ⁻¹' (railFrame 0 '' S)) := by
  rw [physical_image]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,(null_signed y).symm⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨signed spaceSign x,?_,signed_twice _ _⟩
    rw [Set.mem_preimage,null_signed,← he,railFrame_twice]
    exact hy

end UniqueCFT.GNS.Spectrum.RailParity
end
