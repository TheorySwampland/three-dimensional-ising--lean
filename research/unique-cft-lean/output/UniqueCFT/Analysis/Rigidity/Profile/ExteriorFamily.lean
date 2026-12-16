module

public import UniqueCFT.Analysis.Rigidity.Profile.ExteriorLinear
import Mathlib.Tactic.Choose

/-! Add the exterior estimates for finitely many retained levels.
The normed spaces and the decay exponents may be different at every
level. The cutoff orders are fixed before the mesh is chosen. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {V : τ → Type*} [∀ e, NormedAddCommGroup (V e)] [∀ e, NormedSpace ℝ (V e)]
    [∀ e, CompleteSpace (V e)] {b : ℕ} {χ ζ : Vector → ℝ} {r s : ℝ}
    {C : ∀ e, V e ≃L[ℝ] V e} {f : ∀ e, Grid (Option ι × Fin 3) → V e}
    {D : Finset τ} {c : τ → ℝ}

theorem exterior_family
    (h : ∀ e ∈ D, Scheme b (separation (Option ι)) (C e) (f e))
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (A d p : ℕ) (hd : 0 < d)
    (hc : ∀ e ∈ D, 0 < c e) :
    ∃ K J : τ → ℝ, (∀ e ∈ D, 0 ≤ K e ∧ 0 ≤ J e) ∧
      ∀ n, 0 < n → ∀ (y : Grid (ι × Fin 3)) (ε S : ℝ),
      let x := site b n y
      let H := (b:ℝ)^n
      0 < ε → ε ≤ S → H ≤ (H*ε)^d → s*S ≤ H^A →
      ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (separation ι).val x →
      ∀ M : τ → ℝ, (∀ e ∈ D, 0 ≤ M e) →
      (∀ e ∈ D, ∀ z, S < ‖z‖ → ‖kernel b (C e) (f e) (extend x z)‖ ≤ M e / ‖z‖^(3+c e)) →
      ∀ (L : ∀ e, V e →L[ℝ] ℝ) (F : τ → Grid (Fin 3) → ℝ),
      (∀ e ∈ D, ∀ z, F e z = L e (normalized (C e) (f e) n (extendGrid y z))) →
      (∀ e ∈ D, Integrable (fun z => exterior χ x ε z • kernel b (C e) (f e) (extend x z))) ∧
      ∀ N R : ℝ,
      |N - ∑ e ∈ D, ∑' z : Grid (Fin 3), truncate χ ζ x ε S (site b n z) * F e z| ≤ R →
      |N - ∑ e ∈ D, (H^3 • L e) (∫ z, exterior χ x ε z • kernel b (C e) (f e) (extend x z))| ≤
        R + ∑ e ∈ D, H^3 * ‖L e‖ * (K e/H^p + J e*M e/S^(c e)) := by
  choose! K J hK hJ ht using fun e he => (h e he).exterior_linear hχ hζ A d p hd (hc e he)
  refine ⟨K,J,fun e he => ⟨hK e he,hJ e he⟩,?_⟩
  intro n hn y ε S x H hε hs hw hu hx hv M hm hg L F hF
  have ha (e) (he : e ∈ D) := ht e he n hn y ε S (M e) hε hs (hm e he) hw hu hx hv
    (hg e he) (L e) (F e) (hF e he)
  refine ⟨fun e he => (ha e he).1,fun N R hR => ?_⟩
  refine (abs_sub_le _ _ _).trans (add_le_add hR ?_)
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => (ha e he).2)

end UniqueCFT.Rigidity.Profile
end
