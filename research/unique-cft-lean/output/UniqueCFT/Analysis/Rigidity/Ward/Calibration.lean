module

public import UniqueCFT.Analysis.Quadrature.Residue
public import UniqueCFT.Analysis.Rigidity.Ward.Annulus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Calibrate the discrete term against the annulus integral at the
same logarithmic time. The error records separately the prescribed
lattice replacement and the summable quadrature defect. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Filter Real Quadrature
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ ρ : Profile.Vector → ℝ} {R C τ : ℝ}

def lattice (χ : Profile.Vector → ℝ) (g : Profile.Vector → E) (r : ℝ) :=
  ∑' z : Index, if z = 0 then 0 else χ (r⁻¹ • castIndex z) • g (castIndex z)

variable [CompleteSpace E]

theorem annulus_calibration {g : Profile.Vector → E}
    (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (hρ : Continuous ρ) (h0 : ρ 0 = 0) (hle : ∀ z, ‖z‖ ≤ ρ z)
    (hscale : ∀ a : ℝ, 0 < a → ∀ x, ρ (a • x) = a * ρ x)
    (hC : 0 ≤ C) (hc : ∀ x, 1 ≤ ρ x → ContDiffAt ℝ 1 g x)
    (hb : ∀ x, 1 ≤ ρ x → ‖g x‖ ≤ C*(ρ x)^(-5/2:ℝ))
    (hd : ∀ x, 1 ≤ ρ x → ‖fderiv ℝ g x‖ ≤ C*(ρ x)^(-7/2:ℝ)) :
    ∃ c : E, ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 ≤ s → 2 ≤ exp s →
      ‖lattice χ g (exp s) - annulus χ g s - c‖ ≤ M*(exp s)^(-1/2:ℝ) := by
  obtain ⟨a,M,hM,ha⟩ := residue_limit hρ hscale (hχ.smooth.of_le (by simp))
    hχ.compact (fun z hz => hχ.one z ((hle z).trans hz)) hC hc hb hd
  refine ⟨a + ∫ z in {z | 1 ≤ ρ z}, χ z • g z,M,hM,fun s hs ht => ?_⟩
  rw [annulus_eq_sub hχ hg hρ h0 hle hs,exp_neg,sub_sub_eq_add_sub,add_sub_right_comm,
    add_sub_add_right_eq_sub]
  exact ha _ ht

theorem calibration {g : Profile.Vector → E →L[ℝ] E}
    {P : ℕ → E →L[ℝ] E} {Λ : E →L[ℝ] E}
    (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (hρ : Continuous ρ) (h0 : ρ 0 = 0) (hle : ∀ z, ‖z‖ ≤ ρ z)
    (hscale : ∀ a : ℝ, 0 < a → ∀ x, ρ (a • x) = a * ρ x)
    (hC : 0 ≤ C) (hc : ∀ x, 1 ≤ ρ x → ContDiffAt ℝ 1 g x)
    (hb : ∀ x, 1 ≤ ρ x → ‖g x‖ ≤ C*(ρ x)^(-5/2:ℝ))
    (hd : ∀ x, 1 ≤ ρ x → ‖fderiv ℝ g x‖ ≤ C*(ρ x)^(-7/2:ℝ))
    (hτ : 0 < τ) (hP : Tendsto (fun j : ℕ => P j - lattice χ g (exp (j*τ))) atTop (𝓝 Λ)) :
    ∃ Γ : E →L[ℝ] E, ∃ M : ℝ, 0 ≤ M ∧
      (∀ᶠ j : ℕ in atTop, ‖P j - annulus χ g (j*τ) - Γ‖ ≤
        ‖P j - lattice χ g (exp (j*τ)) - Λ‖ + M*(exp (j*τ))^(-1/2:ℝ)) ∧
      ∀ y, Tendsto (fun j : ℕ => P j y - annulus χ g (j*τ) y) atTop (𝓝 (Γ y)) := by
  obtain ⟨a,M,hM,ha⟩ := annulus_calibration hχ hg hρ h0 hle hscale hC hc hb hd
  have ht : Tendsto (fun j : ℕ => exp (j*τ)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hτ)
  have hi : ∀ᶠ j : ℕ in atTop, ‖P j - annulus χ g (j*τ) - (Λ+a)‖ ≤
      ‖P j - lattice χ g (exp (j*τ)) - Λ‖ + M*(exp (j*τ))^(-1/2:ℝ) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 2)] with j hj
    rw [show P j - annulus χ g (j*τ) - (Λ+a) =
      P j - lattice χ g (exp (j*τ)) - Λ +
        (lattice χ g (exp (j*τ)) - annulus χ g (j*τ) - a) by abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (ha _ (by positivity) hj))
  have hu : Tendsto (fun j : ℕ => M*(exp (j*τ))^(-1/2:ℝ)) atTop (𝓝 0) := by
    rw [neg_div]
    simpa only [mul_zero] using!
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp ht).const_mul M
  have hv : Tendsto (fun j : ℕ => P j - annulus χ g (j*τ)) atTop (𝓝 (Λ+a)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hw := (tendsto_iff_norm_sub_tendsto_zero.mp hP).add hu
    rw [add_zero] at hw
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
      (.of_forall fun _ => norm_nonneg _) hi
  refine ⟨Λ+a,M,hM,hi,fun y => ?_⟩
  exact ((ContinuousLinearMap.apply ℝ E y).continuous.tendsto _).comp hv

end UniqueCFT.Rigidity.Ward
end
