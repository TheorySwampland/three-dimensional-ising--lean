module

public import UniqueCFT.Conformal.Pressure.Orbit.Support

/-! The two off-diagonal matrix units, their graph vectors and the
coordinate identities needed to read the modular action on the vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Ω ψ : H)

private theorem matrix_star {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (i j : Fin 2) :
    star (matrixUnit i j : Aux 2 E →L[ℂ] Aux 2 E) = matrixUnit j i := by
  apply entry_ext
  intro a b
  rw [entry_star, matrixUnit_entry, matrixUnit_entry]
  by_cases h : b = i <;> by_cases k : a = j <;> simp [h, k]

theorem star_left (i j : Fin 2) :
    star (left i j : Pair H →L[ℂ] Pair H) = left j i := matrix_star i j

theorem star_right (i j : Fin 2) :
    star (right i j : Pair H →L[ℂ] Pair H) = right j i := by
  rw [right, right, ← diag_star, matrix_star]

abbrev T := (corner M Ω ψ).compress (left 0 1)

abbrev R := (corner M Ω ψ).compress (right 0 1)

abbrev x := T M Ω ψ (corner M Ω ψ).point

abbrev y := R M Ω ψ (corner M Ω ψ).point

theorem T_mem : T M Ω ψ ∈ (corner M Ω ψ).algebra := (corner M Ω ψ).mem (left_mem M 0 1)

theorem R_mem : R M Ω ψ ∈ (corner M Ω ψ).algebra.commutant :=
  Support.compress_dual _ _ (right_mem M 0 1)

theorem graph_x (hΩ : ‖Ω‖ = 1) : ∃ z, Graph (S M Ω ψ) (x M Ω ψ) z ∧ ‖z‖ ≤ 1 := by
  refine ⟨_, local_graph (corner M Ω ψ).cyclic (corner M Ω ψ).dual (T_mem M Ω ψ), ?_⟩
  rw [T, Corner.star_compress, star_left]
  apply ((K M Ω ψ).toSubmodule.norm_orthogonalProjectionOnto_apply_le
    (left 1 0 (source Ω ψ))).trans
  rw [left_zero, norm_slot, hΩ]

theorem graph_y (hΩ : ‖Ω‖ = 1) : ∃ z, Graph (S M Ω ψ).symplComp (y M Ω ψ) z ∧ ‖z‖ ≤ 1 := by
  refine ⟨_, commutant_graph (corner M Ω ψ).cyclic (corner M Ω ψ).dual (R_mem M Ω ψ), ?_⟩
  rw [R, Corner.star_compress, star_right]
  apply ((K M Ω ψ).toSubmodule.norm_orthogonalProjectionOnto_apply_le
    (right 1 0 (source Ω ψ))).trans
  rw [right_zero, norm_slot, hΩ]

variable {M Ω ψ}

theorem val_x (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (ψ : H) :
    (x M Ω ψ).val = slot 0 1 ψ := by
  change (K M Ω ψ).toSubmodule.starProjection (left 0 1 (source Ω ψ)) = _
  rw [left_one, Submodule.starProjection_eq_self_iff]
  exact slot01_mem h' ψ

theorem val_y (h : UniqueCFT.Modular.Cyclic M Ω) (ψ : H) :
    (y M Ω ψ).val = slot 1 0 ψ := by
  change (K M Ω ψ).toSubmodule.starProjection (right 0 1 (source Ω ψ)) = _
  rw [right_one, Submodule.starProjection_eq_self_iff]
  exact slot10_mem h ψ

theorem project_compress (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (A : Pair H →L[ℂ] Pair H) (v : K M Ω ψ) :
    project M Ω ψ 0 0 ((corner M Ω ψ).compress A v) = A v.val 0 0 := by
  apply ext_inner_left ℂ
  intro u
  have he := (corner M Ω ψ).inner_compress (⟨_, slot00_mem h h' ψ u⟩) v A
  change ⟪slot 0 0 u, ((corner M Ω ψ).compress A v).val⟫_ℂ = ⟪slot 0 0 u,A v.val⟫_ℂ at he
  rw [slot_apply, inner_put_left, inner_put_left, inner_put_left, inner_put_left] at he
  exact he

theorem project_T (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (v : K M Ω ψ) :
    project M Ω ψ 0 0 (T M Ω ψ v) = project M Ω ψ 1 0 v := by
  rw [T, project_compress h h', left, matrixUnit_apply, put_apply, ite_eq_left rfl]
  rfl

theorem project_R (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (v : K M Ω ψ) :
    project M Ω ψ 0 0 (R M Ω ψ v) = project M Ω ψ 0 1 v := by
  rw [R, project_compress h h', right, diag_apply, matrixUnit_apply, put_apply, ite_eq_left rfl]
  rfl

end UniqueCFT.Entropy.Pressure.Orbit
end

