module

public import NonzeroQFT.AngularGeneration
public import NonzeroQFT.EuclideanPullback
public import NonzeroQFT.EuclideanRotation

import NonzeroQFT.AngularLattice

/-! Transfer of coordinate-plane symmetries to cutoff rotation defects. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped Topology

private theorem rotationTestCLM_mul {n : ℕ} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.transpose * A = 1) (hB : B.transpose * B = 1)
    (hAB : (A * B).transpose * (A * B) = 1) (f : Test 2 n) :
    rotationTestCLM (A * B) hAB f = rotationTestCLM B hB (rotationTestCLM A hA f) := by
  ext x
  simp only [rotationTestCLM_apply, Matrix.mulVec_mulVec]

/-- Invariance under all coordinate-plane rotations implies invariance under every proper
rotation on any family of tests preserved by orthogonal pullback. -/
theorem rotationTestCLM_invariant_of_planeRotation_on (M : MomentDistribution)
    (P : ∀ n, Test 2 n → Prop)
    (hP : ∀ n (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (f : Test 2 n),
      P n f → P n (rotationTestCLM Q hQ f))
    (hplane : ∀ (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) (n : ℕ) (f : Test 2 n),
      P n f → M n (rotationTestCLM (planeRotation i j θ) (planeRotation_orthogonal hij θ) f) = M n f)
    (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hdet : Q.det = 1) (f : Test 2 n) (hf : P n f) :
    M n (rotationTestCLM Q hQ f) = M n f := by
  obtain ⟨α, β, γ, rfl⟩ := exists_planeRotation_product hQ hdet
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hα := planeRotation_orthogonal h12 α
  have hβ := planeRotation_orthogonal h01 β
  have hγ := planeRotation_orthogonal h12 γ
  have hαβ : (planeRotation 1 2 α * planeRotation 0 1 β).transpose *
      (planeRotation 1 2 α * planeRotation 0 1 β) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (planeRotation 1 2 α).transpose,
      hα, one_mul, hβ]
  have hfα := hP n (planeRotation 1 2 α) hα f hf
  have hfαβ := hP n (planeRotation 0 1 β) hβ (rotationTestCLM _ hα f) hfα
  rw [rotationTestCLM_mul hαβ hγ, rotationTestCLM_mul hα hβ,
    hplane 1 2 h12 γ n _ hfαβ, hplane 0 1 h01 β n _ hfα, hplane 1 2 h12 α n f hf]

/-- Invariance under all coordinate-plane rotations implies invariance under every proper rotation. -/
theorem rotationTestCLM_invariant_of_planeRotation (M : MomentDistribution)
    (hplane : ∀ (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) (n : ℕ) (f : Test 2 n),
      M n (rotationTestCLM (planeRotation i j θ) (planeRotation_orthogonal hij θ) f) = M n f)
    (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hdet : Q.det = 1) (f : Test 2 n) : M n (rotationTestCLM Q hQ f) = M n f :=
  rotationTestCLM_invariant_of_planeRotation_on M (fun _ _ => True) (fun _ _ _ _ h => h)
    (fun i j hij θ n f _ => hplane i j hij θ n f) n Q hQ hdet f trivial

/-- The difference of two convergent cutoff moments tends to zero when the joint limit is
invariant under the generating coordinate-plane rotations. -/
theorem CutoffJointConvergence.vanishingRotationDefect_of_planeRotation
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {a : ℕ → ℝ}
    {M : MomentDistribution} (hc : CutoffJointConvergence ν p a M)
    (hplane : ∀ (i j : Fin 3) (hij : i ≠ j) (θ : ℝ) (n : ℕ) (f : Test 2 n),
      M n (rotationTestCLM (planeRotation i j θ) (planeRotation_orthogonal hij θ) f) = M n f) :
    VanishingRotationDefect ν p a := by
  intro n Q hQ hdet f g hfg
  have hg : g = rotationTestCLM Q hQ f := SchwartzMap.ext fun x =>
    (hfg x).trans (rotationTestCLM_apply Q hQ f x).symm
  have hinv : M n g = M n f := by
    rw [hg, rotationTestCLM_invariant_of_planeRotation M hplane n Q hQ hdet f]
  simpa only [hinv, sub_self] using (hc n g).sub (hc n f)

private theorem planeRotation_quarterTurn_mulVec (i j : Fin 3) (hij : i ≠ j) (x : Point 2) :
    (planeRotation i j (Real.pi / 2)).mulVec x =
      Function.update (Function.update x i (-x j)) j (x i) := by
  unfold planeRotation
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  funext k
  by_cases hki : k = i
  · subst k
    rw [coordinatePlaneRotation_mulVec_left hij]
    simp [hij]
  · by_cases hkj : k = j
    · subst k
      rw [coordinatePlaneRotation_mulVec_right hij]
      simp
    · rw [coordinatePlaneRotation_mulVec_other hki hkj]
      simp [hki, hkj]

/-- Exact quarter-turn symmetry on every positive mesh makes the real angular orbit of the
limiting joint distribution periodic with period `π / 2`. -/
theorem CutoffJointConvergenceAlong.planeRotation_periodic
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    {l : Filter ℕ} [l.NeBot] (hc : CutoffJointConvergenceAlong ν.val p a M l)
    (ha : ∀ k, 0 < a k) (i j : Fin 3) (hij : i ≠ j) (n : ℕ) (f : Test 2 n) :
    Function.Periodic
      (fun θ : ℝ => M n (rotationTestCLM (planeRotation i j θ) (planeRotation_orthogonal hij θ) f))
      (Real.pi / 2) := by
  intro θ
  let R (φ : ℝ) := rotationTestCLM (n := n) (planeRotation i j φ) (planeRotation_orthogonal hij φ)
  change M n (R (θ + Real.pi / 2) f) = M n (R θ f)
  have hrotate : R (θ + Real.pi / 2) f = R (Real.pi / 2) (R θ f) := by
    ext x
    simp only [R, rotationTestCLM_apply, planeRotation_add hij, Matrix.mulVec_mulVec]
  rw [hrotate]
  apply tendsto_nhds_unique (hc n (R (Real.pi / 2) (R θ f)))
  refine (hc n (R θ f)).congr fun k => ?_
  symm
  apply cutoffJointMoment_quarterTurn ν p (ha k) i j hij
  intro x
  simp only [R, rotationTestCLM_apply, planeRotation_quarterTurn_mulVec i j hij]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
