module

public import UniqueCFT.Analysis.Rigidity.Profile.ExteriorSum
import Mathlib.Tactic.Positivity

/-! Apply a possibly scale-dependent real coordinate to the
exterior integration formula. The lattice sum is left unnormalized
and the continuum term acquires the factor H cubed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {b n : ℕ} {R D : ℝ}

omit [CompleteSpace V] in
private theorem undo_volume (L : V →L[ℝ] ℝ) (X Y : V) {H : ℝ} (hH : 0 < H)
    (he : ‖(H^3)⁻¹ • X - Y‖ ≤ D) :
    |L X - H^3 * L Y| ≤ H^3 * ‖L‖ * D := by
  have hp := pow_pos hH 3
  have hh : L X - H^3 * L Y = H^3 * L ((H^3)⁻¹ • X - Y) := by
    rw [map_sub,map_smul,smul_eq_mul,mul_sub,mul_inv_cancel_left₀ hp.ne']
  rw [hh,abs_mul,abs_of_pos hp,mul_assoc,←Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hp.le

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {χ ζ : Vector → ℝ}
    {r s c : ℝ} {C : V ≃L[ℝ] V} {f : Grid (Option ι × Fin 3) → V}

theorem Scheme.exterior_linear (h : Scheme b (separation (Option ι)) C f)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (A d p : ℕ) (hd : 0 < d) (hc : 0 < c) :
    ∃ K J : ℝ, 0 ≤ K ∧ 0 ≤ J ∧ ∀ n, 0 < n → ∀ (y : Grid (ι × Fin 3)) (ε S M : ℝ),
      let x := site b n y
      let H := (b:ℝ)^n
      0 < ε → ε ≤ S → 0 ≤ M → H ≤ (H*ε)^d → s*S ≤ H^A →
      ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (separation ι).val x →
      (∀ z, S < ‖z‖ → ‖kernel b C f (extend x z)‖ ≤ M / ‖z‖^(3+c)) →
      ∀ (L : V →L[ℝ] ℝ) (F : Grid (Fin 3) → ℝ),
      (∀ z, F z = L (normalized C f n (extendGrid y z))) →
      Integrable (fun z => exterior χ x ε z • kernel b C f (extend x z)) ∧
      |(∑' z : Grid (Fin 3), truncate χ ζ x ε S (site b n z) * F z) -
        (H^3 • L) (∫ z, exterior χ x ε z • kernel b C f (extend x z))| ≤
          H^3 * ‖L‖ * (K/H^p + J*M/S^c) := by
  obtain ⟨K,J,hK,hJ,he⟩ := h.exterior_sum hχ hζ A d p hd hc
  refine ⟨K,J,hK,hJ,?_⟩
  intro n hn y ε S M x H hε hs hm hw hu hx hv ht L F hF
  obtain ⟨hi,hg⟩ := he n hn y ε S M hε hs hm hw hu hx hv ht
  have hH : 0 < H := pow_pos (base_pos h.base) n
  have hb : ∀ z, truncate χ ζ x ε S z ≠ 0 → ‖z‖ ≤ s*S :=
    fun _ hz => hζ.truncate_outer (hε.trans_le hs) hz
  refine ⟨hi,?_⟩
  have hh := undo_volume L _ _ hH hg
  rw [grid_sum h.base hb n,map_sum] at hh
  change |(∑' z : Grid (Fin 3), truncate χ ζ x ε S (site b n z) • F z) - _| ≤ _
  rw [grid_sum h.base hb n,smul_apply,smul_eq_mul]
  simpa only [hF,map_smul,smul_eq_mul,H,x] using hh

end UniqueCFT.Rigidity.Profile
end
