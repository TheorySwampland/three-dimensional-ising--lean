module

public import UniqueCFT.Conformal.Radial.FactorGeometry
public import UniqueCFT.Conformal.Radial.Mirror
public import UniqueCFT.Conformal.Diamond.Scale
import Mathlib.Tactic.Ring

/-! Translated inversion on real test functions. The two poles of
the factorization belong to the open zero set of the input test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Factor

open Coupling QFTInfra.Foundation Diamond
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {y : Point 2} {f : RealTest} (Δ : ℝ)

theorem inv_neg (y : Point 2) : Kelvin.inv (-y) = -Kelvin.inv y := by
  simp [Kelvin.inv,radius]

theorem shifted (hf : HasCompactSupport ⇑f) (hz : -y ∉ tsupport ⇑f) :
    Kelvin.Good (f.compSubConstCLM ℝ y) := by
  let e := Homeomorph.subRight y
  refine ⟨hf.comp_homeomorph e,?_⟩
  change (0 : Point 2) ∉ tsupport (⇑f ∘ ⇑e)
  rw [tsupport_comp_eq_preimage]
  exact fun h => hz (by simpa using (show (0:Point 2)-y ∈ tsupport ⇑f from h))

theorem twice (hf : Kelvin.Good f) (hz : -y ∉ tsupport ⇑f) :
    Kelvin.Good ((Kelvin.test Δ f hf).compSubConstCLM ℝ (Kelvin.inv y)) := by
  refine shifted (Kelvin.test_good Δ f hf).1 ?_
  intro he
  obtain ⟨x,hx,h⟩ := Kelvin.test_support Δ f hf he
  have hy : x = -y := Kelvin.inv_bijective.1 (h.trans (inv_neg y).symm)
  exact hz (hy ▸ hx)

theorem coordinates (hy : y ≠ 0) (x : Point 2) :
    (mirror y).motion (Real.exp (-Real.log (sqLength y)⁻¹) • (x-Kelvin.inv y)) = point y x := by
  rw [Real.exp_neg,Real.exp_log (inv_pos.mpr (sqLength_pos hy)),inv_inv,mirror_apply]
  exact point_mirror hy x

theorem test (hy : y ≠ 0) (hf : Kelvin.Good f) (hz : -y ∉ tsupport ⇑f) :
    Kelvin.test Δ (f.compSubConstCLM ℝ y) (shifted hf.1 hz) =
      (scaleTest Δ (Real.log (sqLength y)⁻¹) ((mirror y).pull
        (Kelvin.test Δ ((Kelvin.test Δ f hf).compSubConstCLM ℝ (Kelvin.inv y))
          (twice Δ hf hz)))).compSubConstCLM ℝ (Kelvin.inv y) := by
  ext x
  have h₀ : f 0 = 0 := not_not.mp fun h => hf.2 (subset_tsupport _ h)
  have h₁ : f (-y) = 0 := not_not.mp fun h => hz (subset_tsupport _ h)
  rw [Kelvin.test_apply,SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.compSubConstCLM_apply,scaleTest_apply,Rigid.pull_apply,coordinates hy,
    Kelvin.test_apply,SchwartzMap.compSubConstCLM_apply,Kelvin.test_apply]
  by_cases hx : x = Kelvin.inv y
  · subst x
    have h : point y (Kelvin.inv y) = 0 := by
      rw [← coordinates hy,sub_self,smul_zero,mirror_zero]
    rw [h,Kelvin.inv_zero,zero_sub,inv_neg,Kelvin.inv_inv,sub_self,h₀,h₁]
    simp
  by_cases h : x = 0
  · subst x
    rw [second hy hx,show specialMap y 0 = 0 by simp [specialMap,sqLength],
      Kelvin.inv_zero,zero_sub,h₁,h₀]
    simp
  rw [points hy hx h,← mul_assoc (radius (point y x) ^ (2*Δ-6)),← mul_assoc,
    ← Real.rpow_def_of_pos (inv_pos.mpr (sqLength_pos hy)),weight hy hx Δ]

end UniqueCFT.Radial.Factor
end
