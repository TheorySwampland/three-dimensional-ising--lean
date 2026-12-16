module

public import UniqueCFT.Conformal.Pressure.Orbit.Factor
public import UniqueCFT.Conformal.Pressure.Orbit.Score

/-! Factorization of a modular translate on a specified vector.
Neither of the two operators is required to be unitary off its support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω ψ : H}

private theorem column (v : K M Ω ψ) (hv : project M Ω ψ 0 0 v = 0) :
    (project M Ω ψ 1 0).adjoint (project M Ω ψ 1 0 v) =
      (corner M Ω ψ).compress (right 0 0) v := by
  rw [adjoint_project]
  change (K M Ω ψ).toSubmodule.orthogonalProjectionOnto (slot 1 0 (v.val 1 0)) =
    (K M Ω ψ).toSubmodule.orthogonalProjectionOnto (right 0 0 v.val)
  apply congrArg
  apply PiLp.ext
  intro i
  rw [slot_apply, put_apply, right, diag_apply, matrixUnit_apply]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1), show v.val 0 0 = 0 from hv, map_zero]
  · rw [ite_eq_left rfl]

private theorem through_column (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)
    {W : K M Ω ψ →L[ℂ] K M Ω ψ} (hw : W ∈ (corner M Ω ψ).algebra)
    (v : K M Ω ψ) (hv : project M Ω ψ 0 0 v = 0) :
    project M Ω ψ 0 0 (W ((project M Ω ψ 1 0).adjoint (project M Ω ψ 1 0 v))) =
      project M Ω ψ 0 0 (W v) := by
  have hb : (corner M Ω ψ).compress (right 0 0) ∈ (corner M Ω ψ).algebra.commutant :=
    Support.compress_dual _ _ (right_mem M 0 0)
  rw [column v hv, ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp hb W hw,
    mul_apply_eq_comp, project_compress h h', right, diag_apply, matrixUnit_apply, put_apply,
    ite_eq_left rfl]
  rfl

theorem product (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (ψ : H) (t : ℝ) :
    actor M Ω ψ t (partner M Ω ψ t ψ) = UniqueCFT.Modular.motion (standard h h') t ψ := by
  have hz : project M Ω ψ 0 0 (UniqueCFT.Modular.motion (S M Ω ψ) t (y M Ω ψ)) = 0 := by
    rw [project_motion h h', project_apply, val_y h, slot_apply, put_apply,
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    exact map_zero _
  rw [partner_apply ψ h h', actor, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, through_column h h' (translate_T M Ω ψ t) _ hz]
  change project M Ω ψ 0 0 (UniqueCFT.Modular.motion (S M Ω ψ) t
    (T M Ω ψ (UniqueCFT.Modular.motion (S M Ω ψ) (-t)
      (UniqueCFT.Modular.motion (S M Ω ψ) t (y M Ω ψ))))) = _
  rw [← motion_add, neg_add_cancel, motion_zero, project_motion h h', project_T h h',
    project_apply, val_y h, slot_coord]

/-- Vacuum modular motion factors into contractions in the two
commuting algebras. Each may depend on the chosen input vector. -/
theorem split_motion (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (ψ : H) (t : ℝ) :
    ∃ a ∈ M, ∃ b ∈ M.commutant, (∀ u, ‖a u‖ ≤ ‖u‖) ∧ (∀ u, ‖b u‖ ≤ ‖u‖) ∧
      a (b ψ) = UniqueCFT.Modular.motion (standard h h') t ψ :=
  ⟨_, actor_mem ψ h t, _, partner_mem ψ h' t,
    actor_norm M Ω ψ t, partner_norm M Ω ψ t, product h h' ψ t⟩

end UniqueCFT.Entropy.Pressure.Orbit
end

