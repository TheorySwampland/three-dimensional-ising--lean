module

public import NonzeroQFT.AngularAEOrbit
public import NonzeroQFT.Angular
public import NonzeroQFT.JointMeasureAngularSymmetry

/-! Rotation of the separated moment distributions from measurable angular profiles. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology

/-- Exact quarter-turn symmetry of the lattice fixes the separated density almost
everywhere. This statement is valid for any measurable version of that density. -/
theorem HasMeasurableSeparatedDensity.ae_quarterTurn
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    {K : CorrelationKernel} {l : Filter ℕ} [l.NeBot]
    (hd : HasMeasurableSeparatedDensity M K) (hc : CutoffJointConvergenceAlong ν.val p a M l)
    (ha : ∀ k, 0 < a k) (n : ℕ) (i j : Fin 3) (hij : i ≠ j) :
    ∀ᵐ x : Config 2 n ∂volume, K n (planeConfigRotation i j hij (Real.pi / 2) x) = K n x := by
  apply hd.ae_rotation_invariant n (planeRotation i j (Real.pi / 2))
    (planeRotation_orthogonal hij _)
  intro g _ _
  have hzero : rotationTestCLM (planeRotation i j 0) (planeRotation_orthogonal hij 0) g = g :=
    SchwartzMap.ext fun x => by
      simp only [rotationTestCLM_apply, planeRotation_zero hij, Matrix.one_mulVec]
  simpa only [zero_add, hzero] using hc.planeRotation_periodic ha i j hij n g 0

/-- The subcritical entire growth bound determines each fixed rotation of the
density almost everywhere. Consequently it determines the action on compact joint
tests supported away from coincidences. -/
theorem HasAEAngularGrowth.rotation_invariant_on_separated_tests
    {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    {K : CorrelationKernel} {l : Filter ℕ} [l.NeBot] (h : HasAEAngularGrowth K)
    (hd : HasMeasurableSeparatedDensity M K) (hc : CutoffJointConvergenceAlong ν.val p a M l)
    (ha : ∀ k, 0 < a k) (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (hdet : Q.det = 1) (f : Test 2 n)
    (hcomp : HasCompactSupport (f : Config 2 n → ℂ))
    (hsep : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n)) :
    M n (rotationTestCLM Q hQ f) = M n f := by
  let P (k : ℕ) (g : Test 2 k) := HasCompactSupport (g : Config 2 k → ℂ) ∧
    Disjoint (tsupport (g : Config 2 k → ℂ)) (coincidenceLocus 2 k)
  apply rotationTestCLM_invariant_of_planeRotation_on M P
    (fun _ A hA _ hg => rotationTestCLM_compact_separated A hA hg.1 hg.2) _ n Q hQ hdet f ⟨hcomp, hsep⟩
  intro i j hij θ k g hg
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have heq : rotationTestCLM (planeRotation i j θ) (planeRotation_orthogonal hij θ) g = g :=
      SchwartzMap.ext fun _ => congrArg g (Subsingleton.elim _ _)
    rw [heq]
  rcases Nat.even_or_odd k with he | ho
  · apply hd.rotation_invariant_of_ae k (planeRotation i j θ) (planeRotation_orthogonal hij θ)
      _ g hg.1 hg.2
    exact h.ae_planeRotation_invariant hk he i j hij (hd.ae_quarterTurn hc ha k i j hij) θ
  · rw [hc.eq_zero_of_odd ho, hc.eq_zero_of_odd ho]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
