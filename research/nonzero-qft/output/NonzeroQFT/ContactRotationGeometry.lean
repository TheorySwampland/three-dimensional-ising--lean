module

public import NonzeroQFT.AngularVolume

/-! Support and collision distances under the pullback of a joint test by a rotation. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- A Lipschitz bound for the inverse rotation in the sup norm of physical space. -/
def rotationInverseBound (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) : ℝ :=
  max 1 ‖(rotationPointEquiv Q hQ).symm.toContinuousLinearMap‖

theorem one_le_rotationInverseBound (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) : 1 ≤ rotationInverseBound Q hQ :=
  le_max_left _ _

/-- Two distinct insertion points that become close in rotated coordinates were already
close before rotation, up to the inverse operator norm. -/
theorem norm_sub_le_rotationInverseBound_mul (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (x y : Point 2) :
    ‖x - y‖ ≤ rotationInverseBound Q hQ * ‖Q.mulVec x - Q.mulVec y‖ := by
  let e := rotationPointEquiv Q hQ
  have h := e.symm.toContinuousLinearMap.le_opNorm (e x - e y)
  change ‖e.symm (e x - e y)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x - e y‖ at h
  rw [map_sub, e.symm_apply_apply, e.symm_apply_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- The same inverse Lipschitz constant bounds configurations independently of their arity. -/
theorem norm_config_le_rotationInverseBound_mul {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (x : Config 2 n) :
    ‖x‖ ≤ rotationInverseBound Q hQ * ‖rotationConfigEquiv Q hQ x‖ := by
  have hL : 0 ≤ rotationInverseBound Q hQ := zero_le_one.trans (one_le_rotationInverseBound Q hQ)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg _))).mpr
  intro i
  have hi : ‖x i‖ ≤ rotationInverseBound Q hQ * ‖Q.mulVec (x i)‖ := by
    simpa using norm_sub_le_rotationInverseBound_mul Q hQ (x i) 0
  exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (rotationConfigEquiv Q hQ x) i) hL)

/-- Pulling back a test concentrated near the coincidence diagonals enlarges the tube
radius by at most the inverse Lipschitz bound, preserving the pair of colliding labels. -/
theorem rotationTestCLM_near_pair {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) {F : Test 2 n} {δ : ℝ}
    (hF : ∀ x : Config 2 n, F x ≠ 0 → ∃ i j : Fin n, i ≠ j ∧ ‖x i - x j‖ ≤ δ)
    (x : Config 2 n) (hx : rotationTestCLM Q hQ F x ≠ 0) :
    ∃ i j : Fin n, i ≠ j ∧ ‖x i - x j‖ ≤ rotationInverseBound Q hQ * δ := by
  obtain ⟨i, j, hij, hpair⟩ := hF (rotationConfigEquiv Q hQ x) hx
  exact ⟨i, j, hij, (norm_sub_le_rotationInverseBound_mul Q hQ (x i) (x j)).trans
    (mul_le_mul_of_nonneg_left hpair (zero_le_one.trans (one_le_rotationInverseBound Q hQ)))⟩

/-- The rotated support is precisely the preimage of the original support. -/
theorem tsupport_rotationTestCLM {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (F : Test 2 n) :
    tsupport (rotationTestCLM Q hQ F : Config 2 n → ℂ) =
      (rotationConfigEquiv Q hQ) ⁻¹' tsupport (F : Config 2 n → ℂ) :=
  tsupport_comp_eq_preimage (F : Config 2 n → ℂ) (rotationConfigEquiv Q hQ).toHomeomorph

theorem hasCompactSupport_rotationTestCLM {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) {F : Test 2 n} (hF : HasCompactSupport (F : Config 2 n → ℂ)) :
    HasCompactSupport (rotationTestCLM Q hQ F : Config 2 n → ℂ) :=
  hF.comp_homeomorph (rotationConfigEquiv Q hQ).toHomeomorph

/-- A compact joint test, including its closed support, lies in a ball of fixed positive radius. -/
theorem exists_closedBall_tsupport_test {n : ℕ} {F : Test 2 n}
    (hF : HasCompactSupport (F : Config 2 n → ℂ)) :
    ∃ R : ℝ, 0 < R ∧ tsupport (F : Config 2 n → ℂ) ⊆ Metric.closedBall 0 R := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Config 2 n)).mp hF.isBounded
  exact ⟨max 1 r, zero_lt_one.trans_le (le_max_left _ _),
    hr.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
