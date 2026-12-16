module

public import UniqueCFT.Conformal.Magnetic.Difference
public import UniqueCFT.Entropy.Planar.Equivalence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The forward stencil need not commute with time reflection.
Symmetrizing the bounded operator preserves its localization and the
cost, and gives the prescribed real vacuum vector in the limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Entropy.PulseWord.Algebra Entropy.Planar Filter
open scoped Topology InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {Ω : E} {M : ℝ → VonNeumannAlgebra E} {g : ℝ → ℝ} {Y : ℝ → E} {ε : ℝ}

/-- Transport to a unitarily equivalent realization of the same net. -/
theorem BoundedDerivative.transport (h : BoundedDerivative Ω M g Y ε)
    (e : E ≃ₗᵢ[ℂ] F) {Ω' : F} (hΩ : e Ω = Ω') {N : ℝ → VonNeumannAlgebra F}
    (hN : ∀ᶠ t : ℝ in 𝓝[>] 0, represent e (M t) ≤ N t) :
    BoundedDerivative Ω' N g (fun t => e (Y t)) ε := by
  subst Ω'
  obtain ⟨B, C, hc, ha, hb⟩ := h
  refine ⟨fun t => e.conjStarAlgEquiv (B t), C, hc, ?_, ?_⟩
  · filter_upwards [ha, hN] with t ht hn
    obtain ⟨hm, hs, he, hl⟩ := ht
    refine ⟨hn (represent_mem e hm), ?_, ?_, (conjugated_norm_le e _).trans hl⟩
    · rw [IsSelfAdjoint, ← map_star, hs.star_eq]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.symm_apply_apply,
      e.inner_map_map, he]
  · have ht := (e.continuous.tendsto 0).comp hb
    rw [map_zero] at ht
    simpa only [Function.comp_def, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      e.symm_apply_apply, map_sub] using ht

def symmetrize (J : Conjugation E) (A : E →L[ℂ] E) : E →L[ℂ] E :=
  (2 : ℝ)⁻¹ • (A + J.push A)

variable {J : Conjugation E} {A : E →L[ℂ] E}

omit [CompleteSpace E] in
theorem symmetrize_norm (J : Conjugation E) (A : E →L[ℂ] E) :
    ‖symmetrize J A‖ ≤ ‖A‖ := by
  rw [symmetrize, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹),
    inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2), two_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (J.push_norm_le A))

theorem symmetrize_self (J : Conjugation E) (h : IsSelfAdjoint A) :
    IsSelfAdjoint (symmetrize J A) := by
  rw [IsSelfAdjoint, symmetrize, star_smul, star_trivial, star_add, ← J.push_star, h.star_eq]

omit [CompleteSpace E] in
theorem symmetrize_apply (hΩ : J.act Ω = Ω) (A : E →L[ℂ] E) :
    symmetrize J A Ω = (2 : ℝ)⁻¹ • (A Ω + J.act (A Ω)) := by
  rw [symmetrize, smul_apply, add_apply, J.push_apply, hΩ]

omit [CompleteSpace E] in
theorem symmetrize_fixed (hΩ : J.act Ω = Ω) (A : E →L[ℂ] E) :
    J.act (symmetrize J A Ω) = symmetrize J A Ω := by
  rw [symmetrize_apply hΩ, RCLike.real_smul_eq_coe_smul (K := ℂ), J.act.map_smulₛₗ,
    map_add, J.twice, add_comm]
  exact congrArg (fun c : ℂ => c • (A Ω + J.act (A Ω))) (Complex.conj_ofReal ((2 : ℝ)⁻¹))

omit [CompleteSpace E] in
theorem symmetrize_centered (hΩ : J.act Ω = Ω) (he : ⟪Ω, A Ω⟫_ℂ = 0) :
    ⟪Ω, symmetrize J A Ω⟫_ℂ = 0 := by
  have hl := J.inner_eq Ω (A Ω)
  have h₀ : ⟪A Ω, Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, he, map_zero]
  rw [hΩ, h₀] at hl
  rw [symmetrize_apply hΩ, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    inner_add_right, he, hl, zero_add, mul_zero]

/-- Time reflection may be imposed after taking the two differences. -/
theorem BoundedDerivative.real (h : BoundedDerivative Ω M g Y ε) (hΩ : J.act Ω = Ω)
    (hm : ∀ᶠ t in 𝓝[>] 0, ∀ a ∈ M t, J.push a ∈ M t)
    (hy : ∀ᶠ t in 𝓝[>] 0, J.act (Y t) = Y t) :
    RealBoundedDerivative Ω M g Y ε J := by
  obtain ⟨B, C, hc, ha, hb⟩ := h
  refine ⟨fun t => symmetrize J (B t), C, hc, ?_, ?_⟩
  · filter_upwards [ha, hm] with t ht hh
    obtain ⟨hv, hs, he, hl⟩ := ht
    exact ⟨real_mem _ (add_mem hv (hh _ hv)), symmetrize_self J hs, symmetrize_centered hΩ he,
      (symmetrize_norm J _).trans hl, symmetrize_fixed hΩ _⟩
  · have hc := (J.act.continuous.tendsto 0).comp hb
    rw [map_zero] at hc
    have ht := (hb.add hc).const_smul ((2 : ℝ)⁻¹)
    rw [zero_add, smul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hy] with t he
    simp only [Function.comp_apply, map_sub, he, symmetrize_apply hΩ]
    rw [sub_add_sub_comm, smul_sub, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

end UniqueCFT.Magnetic
end
