module

public import UniqueCFT.Analysis.Rigidity.Profile.Cutoff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! For an even cutoff the moving normal is odd. Consequently an
even channel paired with the quadratic velocity contributes zero
on the entire small annulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Cutoff

open MeasureTheory

variable {χ : Vector → ℝ} {r : ℝ}

theorem normal_odd (h : Cutoff χ r) (he : ∀ z, χ (-z) = χ z) (x u : Vector) :
    fderiv ℝ χ (-x) u = -fderiv ℝ χ x u := by
  have hd (y v : Vector) : HasDerivAt (fun t : ℝ => χ (y+t • v))
      (fderiv ℝ χ y v) 0 := by
    have ht := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
    rw [one_smul] at ht
    exact (h.smooth.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  have hf : (fun t : ℝ => χ (-x+t • u)) = (fun t : ℝ => χ (x+t • -u)) := by
    funext t
    rw [←he (x+t • -u),neg_add,smul_neg,neg_neg]
  have hv := hd (-x) u
  rw [hf] at hv
  exact (hv.unique (hd x (-u))).trans (map_neg _ _)

theorem odd_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : Cutoff χ r) (he : ∀ z, χ (-z) = χ z)
    {Q : Vector → Vector} {g : Vector → V} (hq : ∀ z, Q (-z) = Q z)
    (hg : ∀ z, g (-z) = g z) (ε : ℝ) :
    (∫ z, fderiv ℝ χ (ε⁻¹ • z) (ε⁻¹ • Q z) • g z) = 0 := by
  let F := fun z => fderiv ℝ χ (ε⁻¹ • z) (ε⁻¹ • Q z) • g z
  have ht (z) : F (-z) = -F z := by
    unfold F
    rw [smul_neg,hq,hg,h.normal_odd he,neg_smul]
  have hv : (∫ z, F z) = -(∫ z, F z) := by
    calc
      _ = ∫ z, F (-z) := by
        simpa [Vector] using (Measure.integral_comp_smul volume F (-1)).symm
      _ = _ := by simp only [ht,integral_neg]
  have hz : (2:ℝ) • (∫ z, F z) = 0 := by
    rw [two_smul,←neg_eq_iff_add_eq_zero]
    exact hv.symm
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

end UniqueCFT.Rigidity.Profile.Cutoff
end
