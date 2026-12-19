module

public import StressTensor.IsingIII.StarCore.Motion.Geometry

/-! Proper orthochronous covariance of magnetic pairs. The inverse
frame acts on real letters by precomposition, so the ordinary Wightman
invariance axiom identifies the moments of all relabeled words. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT UniqueCFT.GNS.Spectrum QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D
open UniqueCFT.GNS QFTInfra.Foundation.Minkowski Matrix

namespace LorentzMotion

variable {L : Matrix (Fin 3) (Fin 3) ℝ}

def letter (hL : IsProperOrthochronous L) : RealTest ≃ RealTest where
  toFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (physical hL).symm
  invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (physical hL)
  left_inv f := by
    apply SchwartzMap.ext
    intro x
    exact congrArg f ((physical hL).symm_apply_apply x)
  right_inv f := by
    apply SchwartzMap.ext
    intro x
    exact congrArg f ((physical hL).apply_symm_apply x)

theorem letter_apply (hL : IsProperOrthochronous L) (f : RealTest) (x : Point 2) :
    letter hL f x = f (metricAdjoint L *ᵥ x) := rfl

variable (R : WightmanFamily 2) (hL : IsProperOrthochronous L)

theorem preserves : (family R).Preserves (letter hL) := by
  intro u
  let g : Test 2 u.length := SchwartzMap.productTensor fun i =>
    SchwartzMap.postcompCLM Complex.ofRealCLM (letter hL (u.get i))
  have hg (x : Config 2 u.length) : g x = ∏ i, (letter hL (u.get i) (x i) : ℂ) := by
    unfold g
    rw [SchwartzMap.productTensor_apply]
    rfl
  change moment R.W (u.map (letter hL)) = moment R.W u
  rw [moment_map _ u _ g hg, moment]
  symm
  apply R.axioms.invariant.2 _ L hL
  intro x
  simp only [hg, tensor_apply, letter_apply]

def unitary : space R ≃ₗᵢ[ℂ] space R :=
  LinearIsometryEquiv.ofSurjective (preserves R hL).action
    ((Wick.total_words R).surjective _ fun u => by
      refine ⟨vector R (u.map (letter hL).symm), ?_⟩
      change (preserves R hL).action ((family R).vector _) = _
      rw [(preserves R hL).action_vector, List.map_map]
      simp [vector])

theorem relabel : Edge.Relabel R (unitary R hL) (letter hL) :=
  (preserves R hL).action_vector

end LorentzMotion

theorem HasPairCore.lorentz {R : WightmanFamily 2} {O : Set (Point 2)}
    (h : HasPairCore R O) (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L) :
    HasPairCore R (L.mulVec '' O) :=
  h.relabel (LorentzMotion.relabel R hL) fun f =>
    Edge.supported_precompose (LorentzMotion.physical hL).toHomeomorph
      (f := f) (f' := LorentzMotion.letter hL f) (fun _ => rfl)

end StressTensor.IsingIII.StarCore
end
