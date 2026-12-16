module

public import UniqueCFT.Analysis.Rigidity.Profile.Window
public import UniqueCFT.Analysis.Rigidity.Profile.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing collisions in the inserted mark and truncating at an
outer radius. Distances are measured in the coordinate sup norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open scoped ContDiff

structure Cutoff (χ : Vector → ℝ) (r : ℝ) : Prop where
  radius : 1 ≤ r
  smooth : ContDiff ℝ ∞ χ
  one : ∀ z, ‖z‖ ≤ 1 → χ z = 1
  zero : ∀ z, r < ‖z‖ → χ z = 0

variable {ι : Type*} [Fintype ι] {χ ζ : Vector → ℝ} {r s ε S : ℝ}

def exterior (χ : Vector → ℝ) (x : Config ι) (ε : ℝ) (z : Vector) : ℝ :=
  1 - ∑ i, χ (ε⁻¹ • (z - place x i))

def truncate (χ ζ : Vector → ℝ) (x : Config ι) (ε S : ℝ) (z : Vector) : ℝ :=
  exterior χ x ε z * ζ (S⁻¹ • z)

namespace Cutoff

theorem compact (h : Cutoff χ r) : HasCompactSupport χ := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vector) r)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h' => hz (h.zero z h')

theorem near (h : Cutoff χ r) (he : 0 < ε) {z : Vector} (hz : ‖z‖ ≤ ε) :
    χ (ε⁻¹ • z) = 1 := by
  apply h.one
  rwa [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ he,mul_one]

theorem far (h : Cutoff χ r) (he : 0 < ε) {z : Vector} (hz : r * ε < ‖z‖) :
    χ (ε⁻¹ • z) = 0 := by
  apply h.zero
  rwa [norm_smul,Real.norm_of_nonneg (by positivity),lt_inv_mul_iff₀ he,mul_comm ε]

theorem smooth_exterior (h : Cutoff χ r) (x : Config ι) (ε : ℝ) :
    ContDiff ℝ ∞ (exterior χ x ε) := by
  unfold exterior
  refine contDiff_const.sub (.sum fun i _ => h.smooth.comp ?_)
  fun_prop

theorem smooth_truncate (h : Cutoff χ r) (k : Cutoff ζ s) (x : Config ι) (ε S : ℝ) :
    ContDiff ℝ ∞ (truncate χ ζ x ε S) := by
  exact (h.smooth_exterior x ε).mul (k.smooth.comp (show
    ContDiff ℝ ∞ (fun z : Vector => S⁻¹ • z) by fun_prop))

theorem truncate_outer (k : Cutoff ζ s) (hS : 0 < S) {x : Config ι} {z : Vector}
    (hz : truncate χ ζ x ε S z ≠ 0) : ‖z‖ ≤ s * S := by
  refine le_of_not_gt fun h' => hz ?_
  rw [truncate,k.far hS h',mul_zero]

theorem extend_norm {x : Config ι} {z : Vector} {R : ℝ} (hR : 0 ≤ R)
    (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) : ‖extend x z‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  rintro ⟨_|i,k⟩
  · exact (norm_le_pi_norm z k).trans hz
  exact (norm_le_pi_norm x (i,k)).trans hx

variable [DecidableEq ι] [Nontrivial ι]

theorem exterior_dist (h : Cutoff χ r) (he : 0 < ε) {x : Config ι}
    (hx : (r+1)*ε ≤ (separation ι).val x) {z : Vector} (hz : exterior χ x ε z ≠ 0) :
    ε ≤ (separation (Option ι)).val (extend x z) := by
  have hr := h.radius
  refine separation_extend_iff.mpr ⟨le_trans ?_ hx,fun i => le_of_not_gt fun hi => hz ?_⟩
  · nlinarith
  rw [exterior,Finset.sum_eq_single i]
  · rw [h.near he (by rw [←dist_eq_norm]; exact hi.le),sub_self]
  · intro j _ hji
    apply h.far he
    rw [←dist_eq_norm]
    have h₁ := le_separation_iff.mp hx i j (Ne.symm hji)
    have h₂ := dist_triangle (place x i) z (place x j)
    rw [dist_comm (place x i) z] at h₂
    nlinarith
  simp

end Cutoff
end UniqueCFT.Rigidity.Profile
end
