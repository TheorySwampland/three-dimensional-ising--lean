module

public import UniqueCFT.Analysis.Rigidity.Profile.Rapid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pointwise reverse comparison stated in physical coordinates,
uniform over all separated points in a polynomially growing box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V}
    {f : Grid ι → V}

theorem Scheme.point_rapid (h : Scheme b δ C f) (A d p : ℕ) (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 0 < n → ∀ (z : Grid ι) (ε : ℝ), 0 < ε →
      (b:ℝ)^n ≤ ((b:ℝ)^n * ε)^d → ‖site b n z‖ ≤ ((b:ℝ)^n)^A →
      ε ≤ δ.val (site b n z) →
      ‖normalized C f n z - kernel b C f (site b n z)‖ ≤ K / ((b:ℝ)^n)^p := by
  obtain ⟨K,hK,hk⟩ := h.rapid (A+2) d p
  refine ⟨K,hK,fun n hn z ε he hl hx hv => ?_⟩
  let H := (b:ℝ)^n
  have hh : 2 ≤ H := by
    have h₂ : (2:ℝ) ≤ b := by exact_mod_cast h.base
    exact h₂.trans ((pow_one _).symm.le.trans (pow_le_pow_right₀ (base_one h.base).le hn))
  have hr := one_le_pow₀ (n := A) (one_le_two.trans hh)
  have hp := pow_pos (base_pos h.base) n
  have ht : extent z ≤ H^(A+2) := by
    refine (extent_of_scale (one_le_two.trans hh) z (realPoint_site h.base n z)).trans ?_
    calc
      _ ≤ (H^A * H)*H := mul_le_mul_of_nonneg_right (by nlinarith only [hx,hh,hr]) hp.le
      _ = H^(A+2) := by ring
  have hu : H * ε ≤ δ.val (realPoint z) := by
    rw [realPoint_site h.base n z,δ.scale _ hp]
    exact mul_le_mul_of_nonneg_left hv hp.le
  have hu' : 1 ≤ H * ε :=
    le_of_pow_le_pow_left₀ hd.ne' (mul_pos hp he).le (by rw [one_pow]; exact one_le_two.trans (hh.trans hl))
  rw [←dist_eq_norm]
  exact hk n z ht (hu'.trans hu) (hl.trans (pow_le_pow_left₀ (mul_pos hp he).le hu d))

end UniqueCFT.Rigidity.Profile
end
