module

public import UniqueCFT.Lattice.Report.Arc.ActionLimit
import Mathlib.Tactic.Abel

/-! The part of the differentiated mean left after insertion and the
chain rule is a stationary functional. Uniqueness holds on the higher
coefficient algebra, so no surjectivity of the parameter projection
is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type}

open Filter TensorProduct
open scoped Topology

variable {ℓ : Local B Y →ₗ[B] B} {V : Local B Y}

variable {L : Local A Y →ₗ[A] A} {R : Module.End B (Local B Y)}
    {S : Module.End A (Local A Y)}

def responseError (D : Differential A B) (L : Local A Y →ₗ[A] A)
    (h : Susceptible ℓ V) (l : B →ₗ[ℝ] ℝ) : Local A Y →ₗ[ℝ] ℝ :=
  l.comp (D.dot.comp (L.restrictScalars ℝ)) -
    l.comp ((ℓ.restrictScalars ℝ).comp (D.dot.rTensor _)) -
    (h.action l).comp (D.project.toLinearMap.rTensor _)

theorem responseError_apply (D : Differential A B) (L : Local A Y →ₗ[A] A)
    (h : Susceptible ℓ V) (l : B →ₗ[ℝ] ℝ) (F : Local A Y) :
    responseError D L h l F = l (D.dot (L F)) - l (ℓ (D.dot.rTensor _ F)) -
      h.action l (D.project.toLinearMap.rTensor _ F) := rfl

theorem responseError_continuous (D : Differential A B) (hL : MeanContinuous L)
    (hℓ : MeanContinuous ℓ) (h : Susceptible ℓ V) (l : B →ₗ[ℝ] ℝ) :
    ScalarContinuous (responseError D L h l) := by
  let _ := localTopology Y
  intro c
  simp only [responseError_apply,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply]
  exact ((hL c (l.comp D.dot)).sub (hℓ (D.dot c) l)).sub (h.continuous l (D.project c))

private theorem elementary_unit (L : Local A Y →ₗ[A] A) (hu : L (unit A Y) = 1) (c : A) :
    L (c ⊗ₜ[ℝ] one Y) = c := by
  rw [tmul_eq_smul_one_tmul,map_smul,show L (1 ⊗ₜ[ℝ] one Y) = 1 from hu,smul_eq_mul,mul_one]

theorem response_unique [FiniteDimensional ℝ B] (D : Differential A B)
    (hL : MeanContinuous L) (hL₁ : L (unit A Y) = 1) (hLr : ∀ F, L (S F) = L F)
    (hℓ : MeanContinuous ℓ) (hℓ₁ : ℓ (unit B Y) = 1)
    (hℓr : ∀ J, ℓ (R J) = ℓ J) (hℓs : ∀ i J, ℓ (shiftA B Y i J) = ℓ J)
    (hu : UniqueStationary S) (hR : D.lowerMap S = R)
    (h : Susceptible ℓ V) (hv : ℓ V = 0)
    (hc : ∀ (F : Local A Y) (l : B →ₗ[ℝ] ℝ),
      let J := D.project.toLinearMap.rTensor _ F
      l (ℓ (D.dotMap S J)) = h.action l J - h.action l (R J))
    (F : Local A Y) (l : B →ₗ[ℝ] ℝ) :
    l (D.dot (L F)) = l (ℓ (D.dot.rTensor _ F)) +
      ∑' i, l (ℓ (prod B Y (D.project.toLinearMap.rTensor _ F) (shiftA B Y i V))) := by
  have hstat (X : Local A Y) : responseError D L h l (S X) = responseError D L h l X := by
    rw [responseError_apply,responseError_apply,hLr,D.dot_apply,D.lower_apply,hR,
      map_add,hℓr,map_add,hc X l]
    abel
  have hzero (c : A) : responseError D L h l (c ⊗ₜ[ℝ] one Y) = 0 := by
    rw [responseError_apply,elementary_unit L hL₁,LinearMap.rTensor_tmul,
      elementary_unit ℓ hℓ₁,LinearMap.rTensor_tmul,h.on_unit l hℓs hv,sub_self,sub_zero]
  have hz := LinearMap.congr_fun (hu _ (responseError_continuous D hL hℓ h l) hstat hzero) F
  rw [responseError_apply,LinearMap.zero_apply,sub_eq_zero,sub_eq_iff_eq_add,add_comm] at hz
  exact hz

end UniqueCFT.Report.Arc
end
