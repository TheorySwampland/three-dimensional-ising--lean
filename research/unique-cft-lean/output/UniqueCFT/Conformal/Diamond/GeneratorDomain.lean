module

public import UniqueCFT.Conformal.Diamond.FlowGenerator
public import UniqueCFT.Conformal.Diamond.ScaleGroup
public import UniqueCFT.Conformal.Diamond.BoostGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The ordinary boost and dilation generators on a compactly smeared
single field in the Wightman vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ} {f : RealTest}

theorem scale_mem (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    GNS.one R f ∈ (scaleGroup hR hs).generatorDomain := by
  refine (scaleFlow hR hs).one_mem_generatorDomain
    (a := fun t => Real.exp (t * (Δ - 3))) (L := fun t x => Real.exp (-t) • x)
    (scaleTest_apply Δ) (by simp) (by fun_prop) (by fun_prop)
    (scaleTest_tendsto Δ) (scaleTest_left Δ) hf

theorem boost_mem (R : WightmanFamily 2) (j : Fin 2)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    GNS.one R f ∈ (boostGroup R j).generatorDomain := by
  refine (boostFlow R j).one_mem_generatorDomain (a := fun _ => 1)
    (L := fun t x => (boost j).act (-t,x)) ?_ ?_ ?_ contDiff_const
    (boostTest_tendsto j) _ hf
  · intro t q x
    change boostTest j t q x = _
    rw [boostTest_adjoint, boostMatrix_adjoint, boostMatrix_apply, one_mul]
  · intro x
    rw [neg_zero, Motion.identity]
  · simp only [boost]
    fun_prop

end UniqueCFT.Diamond
end
