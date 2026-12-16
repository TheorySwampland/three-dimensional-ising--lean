module

public import UniqueCFT.Analysis.Stencil.Taylor
public import UniqueCFT.Conformal.Magnetic.Bounded
public import UniqueCFT.Geometry.Wedge.Conjugate
import Mathlib.Tactic.Ring

/-! Finite differences of a vacuum-preserving unitary orbit. We use
real weights on the operators themselves. This simultaneously preserves
self-adjointness, localization and vanishing vacuum expectation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Geometry.Wedge Stencil ContinuousLinearMap
open scoped InnerProductSpace ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem conjugated_norm_le (u : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) :
    ‖u.conjStarAlgEquiv A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, u.norm_map]
  exact (A.le_opNorm _).trans_eq (by rw [u.symm.norm_map])

theorem real_mem {M : VonNeumannAlgebra E} {A : E →L[ℂ] E} (r : ℝ) (ha : A ∈ M) :
    r • A ∈ M := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact M.toStarSubalgebra.smul_mem ha _

def difference (n : ℕ) (t : ℝ) (U : ℝ → Motion E) (A : E →L[ℂ] E) : E →L[ℂ] E :=
  Stencil.slope n t fun s => (U s).conjStarAlgEquiv A

variable {n : ℕ} {t : ℝ} {U : ℝ → Motion E} {Ω : E} {A : E →L[ℂ] E}

theorem difference_mem (n : ℕ) (t : ℝ) {M : VonNeumannAlgebra E}
    (h : ∀ s, (U s).conjStarAlgEquiv A ∈ M) : difference n t U A ∈ M := by
  unfold difference Stencil.slope
  apply real_mem
  exact M.toStarSubalgebra.sum_mem fun _ _ => real_mem _ (h _)

theorem difference_self (n : ℕ) (t : ℝ) (U : ℝ → Motion E) (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (difference n t U A) := by
  simp only [IsSelfAdjoint, difference, Stencil.slope, star_sum, star_smul, star_trivial, ← map_star,
    ha.star_eq]

theorem difference_norm (n : ℕ) (ht : 0 < t) (U : ℝ → Motion E) (A : E →L[ℂ] E) :
    ‖difference n t U A‖ ≤ t⁻¹ * (cost n * ‖A‖) :=
  norm_slope ht fun _ => conjugated_norm_le _ _

theorem difference_vacuum (n : ℕ) (t : ℝ) (hv : ∀ s, U s Ω = Ω) (A : E →L[ℂ] E) :
    difference n t U A Ω = Stencil.slope n t fun s => U s (A Ω) := by
  have he (s : ℝ) : (U s).symm Ω = Ω := (U s).symm_apply_eq.mpr (hv s).symm
  simp only [difference, Stencil.slope, smul_apply, sum_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, he]

theorem difference_centered (n : ℕ) (t : ℝ) (hv : ∀ s, U s Ω = Ω) (A : E →L[ℂ] E) :
    ⟪Ω, difference n t U A Ω⟫_ℂ = 0 := by
  have he (s : ℝ) : ⟪Ω, U s (A Ω)⟫_ℂ = ⟪Ω, A Ω⟫_ℂ := by
    simpa only [hv] using (U s).inner_map_map Ω (A Ω)
  have hr (r : ℝ) (x : E) : ⟪Ω, r • x⟫_ℂ = r • ⟪Ω, x⟫_ℂ := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right]
  rw [difference_vacuum n t hv]
  simp only [Stencil.slope, hr, inner_sum, he, ← Finset.sum_smul, sum_weight, zero_smul, smul_zero]

/-- The two terms come respectively from cutting off the initial
observable and from approximating the derivative of the uncut orbit. -/
theorem difference_error (n : ℕ) (ht : 0 < t) (hv : ∀ s, U s Ω = Ω)
    (A : E →L[ℂ] E) {v : E} {L : ℝ} (hs : ContDiff ℝ ∞ (fun s => U s v))
    (hb : ∀ s, ‖iteratedDeriv (n+2) (fun x => U x v) s‖ ≤ L) :
    ‖difference n t U A Ω - deriv (fun s => U s v) 0‖ ≤
      t⁻¹ * (cost n * ‖A Ω - v‖) + errorCost n * L * t^(n+1) := by
  rw [difference_vacuum n t hv]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Stencil.slope n t (fun s => U s v)) _).trans
    (add_le_add ?_ (norm_slope_sub_deriv n ht hs hb))
  rw [← slope_sub]
  exact norm_slope ht fun i => by rw [← map_sub, (U _).norm_map]

end UniqueCFT.Magnetic
end
