module

public import UniqueCFT.Analysis.Rigidity.Ward.Replacement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! The finite contact term, the lattice replacement, and the
continuum quadrature correction combine into a single constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Real Quadrature
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {χ ρ : Profile.Vector → ℝ} {R K c τ C : ℝ} {g : Profile.Vector → E} {f : Index → E}

theorem replacement_limit (hχ : Profile.Cutoff χ R) (hc : 0 < c) (hK : 0 ≤ K)
    (hf : ∀ z, 1 < ‖castIndex z‖ → ‖f z - g (castIndex z)‖ ≤ K / ‖castIndex z‖^(3+c))
    (hτ : 0 < τ) (A : E) :
    Tendsto (fun j : ℕ =>
      (A + ∑' z, χ ((exp (j*τ))⁻¹ • castIndex z) • f z) - lattice χ g (exp (j*τ)))
      atTop (𝓝 (A + ∑' z, (f-principal g) z)) := by
  obtain ⟨_,M,_,ht⟩ := replacement hχ hc hK hf
  have he : Tendsto (fun j : ℕ => exp (j*τ)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hτ)
  have hu : Tendsto (fun j : ℕ => M/(exp (j*τ))^c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hc).comp he)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [he.eventually (eventually_ge_atTop 1)] with j hj
  rw [add_sub_assoc,add_sub_add_left_eq_sub]
  exact ht _ hj

theorem calibrated_sum (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (hρ : Continuous ρ) (h0 : ρ 0 = 0) (hle : ∀ z, ‖z‖ ≤ ρ z)
    (hscale : ∀ a : ℝ, 0 < a → ∀ x, ρ (a • x) = a * ρ x)
    (hC : 0 ≤ C) (hs : ∀ x, 1 ≤ ρ x → ContDiffAt ℝ 1 g x)
    (hb : ∀ x, 1 ≤ ρ x → ‖g x‖ ≤ C*(ρ x)^(-5/2:ℝ))
    (hd : ∀ x, 1 ≤ ρ x → ‖fderiv ℝ g x‖ ≤ C*(ρ x)^(-7/2:ℝ))
    (hc : 0 < c) (hK : 0 ≤ K)
    (hf : ∀ z, 1 < ‖castIndex z‖ → ‖f z - g (castIndex z)‖ ≤ K / ‖castIndex z‖^(3+c))
    (A : E) :
    ∃ Γ : E, ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧ ∀ s : ℝ, 0 ≤ s → 2 ≤ exp s →
      ‖(A + ∑' z, χ ((exp s)⁻¹ • castIndex z) • f z) - annulus χ g s - Γ‖ ≤
        M/(exp s)^c + N*(exp s)^(-1/2:ℝ) := by
  obtain ⟨a,N,hN,ha⟩ := annulus_calibration hχ hg hρ h0 hle hscale hC hs hb hd
  obtain ⟨_,M,hM,ht⟩ := replacement hχ hc hK hf
  let b := ∑' z, (f-principal g) z
  refine ⟨A+b+a,M,N,hM,hN,fun s h₁ h₂ => ?_⟩
  let T := ∑' z, weighted χ f (exp s) z
  change ‖A+T-annulus χ g s-(A+b+a)‖ ≤ _
  rw [show A+T-annulus χ g s-(A+b+a) =
    (T-lattice χ g (exp s)-b) + (lattice χ g (exp s)-annulus χ g s-a) by abel]
  exact (norm_add_le _ _).trans (add_le_add (ht _ (one_le_two.trans h₂)) (ha _ h₁ h₂))

end UniqueCFT.Rigidity.Ward
end
