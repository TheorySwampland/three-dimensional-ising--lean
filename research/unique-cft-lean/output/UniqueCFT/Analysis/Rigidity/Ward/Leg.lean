module

public import UniqueCFT.Analysis.Rigidity.Ward.Flux
public import UniqueCFT.Analysis.Rigidity.Ward.Nilpotent
import Mathlib.Tactic.Abel

/-! The local one-step identity determines the infinitesimal equation
on one marked slot. The proof uses only the nilpotent logarithmic
generators and a two-endpoint differential equation. In particular
it keeps the skew part of the one-slot variation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →L[ℝ] E} {D S : F →L[ℝ] F} {J : ℝ → F →L[ℝ] F}
    {p δ : E →L[ℝ] F} {Γ : F →L[ℝ] F} {τ : ℝ}

def discrepancy (A : E →L[ℝ] E) (D : F →L[ℝ] F)
    (p L : E →L[ℝ] F) (J : ℝ → F →L[ℝ] F) (t : ℝ) : E →L[ℝ] F :=
  twist A D L t - L - (J t).comp p

def forcing (A : E →L[ℝ] E) (D : F →L[ℝ] F) (p L : E →L[ℝ] F)
    (S : F →L[ℝ] F) : E →L[ℝ] F :=
  L.comp A - D.comp L - S.comp p

variable [CompleteSpace E] [CompleteSpace F]

theorem discrepancy_deriv (hp : ∀ x, p (A x) = D (p x)) (h : Flux D J S)
    (L : E →L[ℝ] F) (t : ℝ) (x : E) :
    HasDerivAt (fun s => discrepancy A D p L J s x)
      (forcing A D p L S x + discrepancy A D p L J t (A x) -
        D (discrepancy A D p L J t x)) t := by
  have ht := ((twist_vector A D L t x).sub_const (L x)).sub (h.deriv t (p x))
  refine ht.congr_deriv ?_
  simp only [discrepancy,forcing,sub_apply,ContinuousLinearMap.comp_apply,hp,map_sub]
  abel

theorem leg_equation (ht : τ ≠ 0) (hA : IsNilpotent A) (hD : IsNilpotent D)
    (hp : ∀ x, p (A x) = D (p x)) (h : Flux D J S)
    (he : ∀ x, twist A D (δ + Γ.comp p) τ x = δ x + Γ (p x) + J τ (p x)) :
    (∀ x, δ (A x) - D (δ x) = D (Γ (p x)) - Γ (D (p x)) + S (p x)) ∧
      ∀ t x, twist A D (δ + Γ.comp p) t x = δ x + Γ (p x) + J t (p x) := by
  let L := δ + Γ.comp p
  have h₀ : discrepancy A D p L J 0 = 0 := by
    ext x
    simp [discrepancy,h.zero]
  have hτ : discrepancy A D p L J τ = 0 := by
    ext x
    simp only [discrepancy,L,sub_apply,add_apply,ContinuousLinearMap.comp_apply,he,zero_apply]
    abel
  obtain ⟨hV,hY⟩ := nilpotent_return ht hA hD h₀ hτ (discrepancy_deriv hp h L)
  constructor
  · intro x
    have hx : forcing A D p L S x = 0 := by rw [hV,zero_apply]
    simp only [forcing,L,sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_add,hp] at hx
    rw [← sub_eq_zero]
    convert hx using 1
    abel
  intro t x
  have hx : discrepancy A D p L J t x = 0 := by rw [hY,zero_apply]
  simp only [discrepancy,L,sub_apply,add_apply,ContinuousLinearMap.comp_apply] at hx
  rw [← sub_eq_zero]
  convert hx using 1
  abel

end UniqueCFT.Rigidity.Ward
end
