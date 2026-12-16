module

public import UniqueCFT.Analysis.Rigidity.Profile.Cutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! A scalar cutoff dilated by a length and translated to a mark
has pure derivative bounds independent of the centre. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Cutoff

open scoped ContDiff

variable {χ : Vector → ℝ} {r : ℝ}

theorem line_deriv (h : Cutoff χ r) (p : ℕ) (x u : Vector) :
    iteratedDeriv p (fun t : ℝ => χ (x+t • u)) 0 =
      iteratedFDeriv ℝ p χ x (fun _ => u) := by
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let g := fun z => χ (x+z)
  have hg : ContDiff ℝ ∞ g := h.smooth.comp (contDiff_const.add contDiff_id)
  have ht : T 1 = u := one_smul ℝ u
  change iteratedDeriv p (g ∘ T) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,T.iteratedFDeriv_comp_right hg _ (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero]
  simp only [g,ht,iteratedFDeriv_comp_add_left,add_zero]

theorem scaled_bound (h : Cutoff χ r) :
    ∃ D : ℕ → ℝ, (∀ p, 0 ≤ D p) ∧ ∀ (p : ℕ) (i : Fin 3) (z a : Vector) (ε : ℝ),
      0 < ε →
      ‖iteratedDeriv p (fun t : ℝ => χ (ε⁻¹ • (z+t • Pi.single i 1-a))) 0‖ ≤ D p / ε^p := by
  choose D hd hD using h.compact.exists_bound_iteratedFDeriv h.smooth
  refine ⟨D,hd,fun p i z a ε he => ?_⟩
  let u : Vector := ε⁻¹ • Pi.single i 1
  let x := ε⁻¹ • (z-a)
  have hu : ‖u‖ = ε⁻¹ := by
    rw [show u = ε⁻¹ • (Pi.single i 1 : Vector) from rfl,norm_smul,Pi.norm_single,
      norm_one,mul_one,Real.norm_of_nonneg (by positivity)]
  have hf (t : ℝ) : ε⁻¹ • (z+t • Pi.single i 1-a) = x+t • u := by
    unfold x u
    module
  simp_rw [hf]
  rw [h.line_deriv]
  refine ((iteratedFDeriv ℝ p χ x).le_opNorm (fun _ => u)).trans ?_
  simp only [hu,Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hD p p le_rfl x) (pow_nonneg he.le p)

end UniqueCFT.Rigidity.Profile.Cutoff
end
