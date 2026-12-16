module

public import UniqueCFT.Analysis.Rigidity.Profile.Cutoff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Simultaneously differentiating each marked point and the
variable of integration in the exterior cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Cutoff

open scoped ContDiff

variable {ι : Type*} [Fintype ι] {χ : Vector → ℝ} {r : ℝ}

theorem exterior_deriv (h : Cutoff χ r) (x u : Config ι) (z w : Vector) (ε : ℝ) :
    HasDerivAt (fun t : ℝ => exterior χ (x+t • u) ε (z+t • w))
      (-(∑ i, fderiv ℝ χ (ε⁻¹ • (z-place x i)) (ε⁻¹ • (w-place u i)))) 0 := by
  have hl (a b : Vector) : HasDerivAt (fun t : ℝ => a+t • b) b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  let G := fun (i : ι) (t : ℝ) => ε⁻¹ • (z+t • w - place (x+t • u) i)
  have hg (i : ι) : HasDerivAt (G i) (ε⁻¹ • (w-place u i)) 0 :=
    ((hl z w).sub (hl (place x i) (place u i))).const_smul ε⁻¹
  have hχ (i : ι) : HasDerivAt (fun t => χ (G i t))
      (fderiv ℝ χ (ε⁻¹ • (z-place x i)) (ε⁻¹ • (w-place u i))) 0 := by
    have hf := (h.smooth.differentiable (by simp) (G i 0)).hasFDerivAt
    have he : G i 0 = ε⁻¹ • (z-place x i) := by simp [G]
    have hd := hf.comp_hasDerivAt (0:ℝ) (hg i)
    rw [he] at hd
    exact hd
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hχ i)).const_sub 1

end UniqueCFT.Rigidity.Profile.Cutoff
end
