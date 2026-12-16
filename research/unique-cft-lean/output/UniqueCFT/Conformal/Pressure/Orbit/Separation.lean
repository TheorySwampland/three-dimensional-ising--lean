module

public import UniqueCFT.Conformal.Pressure.Orbit.Basic
public import UniqueCFT.Analysis.Modular.Relation
import Mathlib.Tactic.Linarith

/-! The real commutant orbit exhausts the symplectic complement inside
the support of a singular state. A single off-diagonal block of an
orthogonal projection suffices to rule out the common perpendicular. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open UniqueCFT.Modular
open scoped InnerProductSpace

open UniqueCFT.Modular.Block

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω ξ : H}

theorem separate (hξ : ξ ∈ Support.orbit M Ω)
    (hs : ξ ∈ (localSpace M Ω).symplComp)
    (hp : ∀ Y ∈ M.commutant, IsSelfAdjoint Y → (⟪Y Ω, ξ⟫_ℂ).re = 0) : ξ = 0 := by
  let G := relation M Ω ξ
  have h₁ : b G Ω + d G ξ = ξ := by
    have he : projection G (pair Ω ξ) = pair Ω ξ :=
      Submodule.starProjection_eq_self_iff.mpr (vacuum_pair M Ω ξ)
    rw [proj_pair] at he
    exact congrArg WithLp.snd he
  have h₂ : c G Ω = a G ξ := by
    have he : projection G (pair (-ξ) Ω) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff G.toSubmodule).mpr (vacuum_perp hs)
    rw [proj_pair] at he
    have ha : a G (-ξ) + c G Ω = 0 := congrArg WithLp.fst he
    rw [map_neg, neg_add_eq_zero] at ha
    exact ha.symm
  have hb : b G ∈ M.commutant := b_commutes M Ω ξ
  have h₃ := hp (b G + star (b G)) (add_mem hb (star_mem hb))
    (by rw [IsSelfAdjoint, star_add, star_star, add_comm])
  rw [add_apply, star_b, h₂, eq_sub_of_add_eq h₁, inner_add_left, inner_sub_left,
    Complex.add_re, Complex.sub_re, show (⟪ξ,ξ⟫_ℂ).re = ‖ξ‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) ξ] at h₃
  have ha := first_estimate G ξ
  rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm (𝕜 := ℂ) ξ (a G ξ)] at ha
  change ‖a G ξ‖ ^ 2 + (‖ξ‖ ^ 2 - 2 * (⟪a G ξ,ξ⟫_ℂ).re + ‖a G ξ‖ ^ 2) +
    2 * ‖b G ξ‖ ^ 2 = ‖ξ‖ ^ 2 at ha
  have h₄ := (Complex.re_le_norm ⟪d G ξ, ξ⟫_ℂ).trans (norm_inner_le_norm _ _)
  have he : projection G (pair ξ 0) = 0 := by
    have hy : ‖d G ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      linarith [second_estimate G ξ, sq_nonneg ‖ξ - d G ξ‖, sq_nonneg ‖c G ξ‖]
    have hx : (⟪d G ξ, ξ⟫_ℂ).re ≤ ‖ξ‖ ^ 2 := by
      nlinarith only [h₄,hy,sq_nonneg (‖ξ‖ - ‖d G ξ‖)]
    have h₅ : a G ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith only [h₃,hx,ha,sq_nonneg ‖b G ξ‖,sq_nonneg ‖a G ξ‖]))
    have h₆ : b G ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith only [h₃,hx,ha,sq_nonneg ‖b G ξ‖,sq_nonneg ‖a G ξ‖]))
    rw [proj_left, h₅, h₆]
    rfl
  have hz := (Submodule.starProjection_apply_eq_zero_iff G.toSubmodule).mp he
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  refine closure_minimal ?_ (isClosed_eq (show Continuous (fun u => ⟪u,ξ⟫_ℂ) by fun_prop)
    continuous_const) hξ
  rintro _ ⟨X,rfl⟩
  simpa only [inner_pair, inner_zero_right, add_zero] using!
    (Submodule.mem_orthogonal _ _).mp hz _ (pair_mem X.property Ω ξ)

end UniqueCFT.Entropy.Pressure.Orbit
end

