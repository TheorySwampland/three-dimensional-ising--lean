module

public import UniqueCFT.Conformal.Pressure.Orbit.Intertwine
public import UniqueCFT.Conformal.Pressure.Orbit.Cocycle

/-! The physical coefficients of the modular translates of two opposite
matrix units are commuting contractions. Their product represents the
vacuum modular motion on the original vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open UniqueCFT.Modular
open scoped InnerProductSpace

open Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Ω ψ : H)

abbrev translate (t : ℝ) := flow (corner M Ω ψ).cyclic (corner M Ω ψ).dual t

def actor (t : ℝ) : H →L[ℂ] H :=
  (project M Ω ψ 0 0).comp
    ((translate M Ω ψ t (T M Ω ψ)).comp (project M Ω ψ 1 0).adjoint)

def partner (t : ℝ) : H →L[ℂ] H :=
  (project M Ω ψ 0 0).comp
    ((translate M Ω ψ t (R M Ω ψ)).comp (project M Ω ψ 0 1).adjoint)

theorem translate_T (t : ℝ) :
    translate M Ω ψ t (T M Ω ψ) ∈ (corner M Ω ψ).algebra :=
  flow_mem (corner M Ω ψ).cyclic (corner M Ω ψ).dual (T_mem M Ω ψ) t

theorem translate_R (t : ℝ) :
    translate M Ω ψ t (R M Ω ψ) ∈ (corner M Ω ψ).algebra.commutant := by
  let c := corner M Ω ψ
  let u := unitary (standard c.cyclic c.dual) t
  have hm : translate M Ω ψ t (R M Ω ψ) ∈ conjugate u c.algebra.commutant :=
    mem_conjugate.mpr ((u.conjStarAlgEquiv.symm_apply_apply (R M Ω ψ)).symm ▸ R_mem M Ω ψ)
  rw [← conjugate_commutant, show conjugate u c.algebra = c.algebra from
    automorphism c.cyclic c.dual t] at hm
  exact hm

private theorem translate_norm (t : ℝ) (i j : Fin 2)
    {W : Pair H →L[ℂ] Pair H} (hw : ∀ v, ‖W v‖ ≤ ‖v‖) (u : H) :
    ‖project M Ω ψ 0 0 (translate M Ω ψ t ((corner M Ω ψ).compress W)
      ((project M Ω ψ i j).adjoint u))‖ ≤ ‖u‖ := by
  apply (project_contract M Ω ψ 0 0 _).trans
  rw [translate, flow, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.norm_map]
  let v := (unitary (S M Ω ψ) t).symm ((project M Ω ψ i j).adjoint u)
  apply ((K M Ω ψ).toSubmodule.norm_orthogonalProjectionOnto_apply_le (W v.val)).trans
  apply (hw v.val).trans
  change ‖v‖ ≤ _
  rw [show ‖v‖ = ‖(project M Ω ψ i j).adjoint u‖ from LinearIsometryEquiv.norm_map _ _,
    adjoint_project]
  exact ((K M Ω ψ).toSubmodule.norm_orthogonalProjectionOnto_apply_le _).trans_eq
    (norm_slot i j u)

theorem actor_norm (t : ℝ) (u : H) : ‖actor M Ω ψ t u‖ ≤ ‖u‖ := by
  apply translate_norm M Ω ψ t 1 0 (W := left 0 1) _ u
  intro v
  rw [left, matrixUnit_apply, put_norm]
  exact PiLp.norm_apply_le _ _

theorem partner_norm (t : ℝ) (u : H) : ‖partner M Ω ψ t u‖ ≤ ‖u‖ := by
  apply translate_norm M Ω ψ t 0 1 (W := right 0 1) _ u
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [right, diag_apply, matrixUnit_apply, put_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) _

variable {M Ω}

theorem actor_mem (h : UniqueCFT.Modular.Cyclic M Ω) (t : ℝ) : actor M Ω ψ t ∈ M :=
  coeff_left h (translate_T M Ω ψ t)

theorem partner_mem (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (t : ℝ) :
    partner M Ω ψ t ∈ M.commutant := coeff_right h' (translate_R M Ω ψ t)

theorem actor_apply (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (t : ℝ) :
    actor M Ω ψ t ψ = project M Ω ψ 0 1 (UniqueCFT.Modular.motion (S M Ω ψ) t (x M Ω ψ)) := by
  have hy : (project M Ω ψ 1 0).adjoint ψ = y M Ω ψ := by
    apply Subtype.ext
    rw [adjoint_project, val_y h]
    exact Submodule.starProjection_eq_self_iff.mpr (slot10_mem h ψ)
  rw [actor, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hy, y,
    ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp (R_mem M Ω ψ) _
      (translate_T M Ω ψ t), mul_apply_eq_comp, project_R h h', translate, flow_apply]

theorem partner_apply (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (t : ℝ) :
    partner M Ω ψ t ψ = project M Ω ψ 1 0 (UniqueCFT.Modular.motion (S M Ω ψ) t (y M Ω ψ)) := by
  have hx : (project M Ω ψ 0 1).adjoint ψ = x M Ω ψ := by
    apply Subtype.ext
    rw [adjoint_project, val_x h']
    exact Submodule.starProjection_eq_self_iff.mpr (slot01_mem h' ψ)
  rw [partner, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx, x,
    ← mul_apply_eq_comp, ← VonNeumannAlgebra.mem_commutant_iff.mp (translate_R M Ω ψ t) _
      (T_mem M Ω ψ), mul_apply_eq_comp, project_T h h', translate, flow_apply]

end UniqueCFT.Entropy.Pressure.Orbit
end

