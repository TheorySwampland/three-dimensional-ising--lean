module

public import UniqueCFT.Lattice.Erasure.Expansion

/-!
# Two pinned replicas with arbitrary bond tests

The joint functional retains both original spin configurations and
the disagreement bonds. In the sector representation the only spin
constraint in the disagreement graph is the positive terminal color.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Graph
open UniqueCFT.Mixing UniqueCFT.Mirror UniqueCFT.Observation
open IsingI.Harnack (coupling)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (h : V → ℝ) (x : V)

/-- Joint functional with terminal signs (+,-) and bonds sampled in
the disagreement sector conditionally on the spins. -/
def joint (F : (V → Bool) → (V → Bool) → Finset E → ℝ) : ℝ :=
  opposite (coupling g) h x (fun σ τ =>
    bondTest (doubled g) (dissent σ τ) (F σ τ) σ)

theorem joint_bonds (F : Finset E → ℝ) :
    joint g h x (fun _ _ => F) = opposite (coupling g) h x (clusterTest g F) := rfl

theorem joint_spins (F : (V → Bool) → (V → Bool) → ℝ) :
    joint g h x (fun σ τ _ => F σ τ) = opposite (coupling g) h x F := by
  simp only [joint, bondTest, ← Finset.sum_mul, bondKernel_sum, one_mul]

theorem joint_mono {F H : (V → Bool) → (V → Bool) → Finset E → ℝ}
    (hle : ∀ σ τ B, F σ τ B ≤ H σ τ B) : joint g h x F ≤ joint g h x H := by
  refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pinnedLaw_nonneg _ _ _ _ _)
      (pinnedLaw_nonneg _ _ _ _ _))
  exact Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hle σ τ B)
    (bondKernel_nonneg _ _ _ _)

theorem joint_nonneg {F : (V → Bool) → (V → Bool) → Finset E → ℝ}
    (hn : ∀ σ τ B, 0 ≤ F σ τ B) : 0 ≤ joint g h x F :=
  Mixture.pairMean_nonneg _ _ _ (pinnedLaw_nonneg _ _ _ _) (pinnedLaw_nonneg _ _ _ _)
    (fun σ τ => bondTest_nonneg _ _ (hn σ τ) _)

theorem joint_sum {ι : Type*} [Fintype ι]
    (F : ι → (V → Bool) → (V → Bool) → Finset E → ℝ) :
    (∑ i, joint g h x (F i)) = joint g h x (fun σ τ B => ∑ i, F i σ τ B) := by
  simp only [joint, opposite, Mixture.pairMean, bondTest, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_comm]

private theorem ordered (J : V → V → ℝ) (F : (V → Bool) → (V → Bool) → ℝ) :
    independent J h (fun σ τ => if σ x = true ∧ τ x = false then F σ τ else 0) =
      pinProb J h x true * pinProb J h x false * opposite J h x F := by
  simp only [independent, opposite, Mixture.pairMean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [← mul_assoc _ _ (F σ τ), mul_mul_mul_comm (pinProb _ _ _ _) _ (pinnedLaw _ _ _ _ σ),
    pinProb_mul_pinnedLaw, pinProb_mul_pinnedLaw]
  cases σ x <;> cases τ x <;> simp

theorem bondTest_joint (D : Finset V) (F : (V → Bool) → Finset E → ℝ) :
    spinAvg (fun τ => Mirror.weight g D τ * bondTest g D (F τ) τ) =
      ∑ B ∈ (g.edges D).powerset, fkBond g D B *
        spinAvg (fun τ => if fkAligned g B τ then F τ B else 0) := by
  simp only [spinAvg, bondTest, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun τ _ => ?_
  unfold bondKernel
  by_cases ha : fkAligned g B τ
  · rw [ite_eq_left ha, ite_eq_left ha]
    have hw : 0 < Mirror.weight g D τ := Real.exp_pos _
    field_simp
  · simp [ha]

/-- The oriented terminal restricts one disagreement-sector color.
The agreement-sector field is unchanged. -/
theorem joint_expansion (F : (V → Bool) → (V → Bool) → Finset E → ℝ) :
    pairNorm g h * (pinProb (coupling g) h x true * pinProb (coupling g) h x false *
      joint g h x F) =
    ∑ S ∈ Finset.univ.powerset, if x ∈ S then 0 else
      spinAvg (fun σ => (Mirror.weight (doubled g) S σ * fieldFactor h S σ) *
        ∑ B ∈ ((doubled g).edges (Finset.univ \ S)).powerset, fkBond (doubled g) (Finset.univ \ S) B *
          spinAvg (fun τ => if fkAligned (doubled g) B τ then
            (if τ x then F (merge S σ τ) (merge S σ (fun v => !τ v)) B else 0) else 0)) := by
  rw [joint, ← ordered h x, common_field_expansion]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hx : x ∈ S
  · have he (σ τ : V → Bool) :
        ¬ (merge S σ τ x = true ∧ merge S σ (fun v => !τ v) x = false) := by
      simp [merge, hx]
    simp [he, hx, spinAvg]
  · rw [ite_eq_right hx]
    refine congrArg spinAvg (funext fun σ => ?_)
    rw [spinAvg_mul_left]
    congr 1
    let W (τ : V → Bool) (B : Finset E) :=
      if τ x then F (merge S σ τ) (merge S σ (fun v => !τ v)) B else 0
    refine Eq.trans ?_ (bondTest_joint (doubled g) (Finset.univ \ S) W)
    refine congrArg spinAvg (funext fun τ => ?_)
    have hu : merge S σ τ x = τ x := ite_eq_right hx
    have hv : merge S σ (fun v => !τ v) x = !τ x := ite_eq_right hx
    rw [hu, hv, dissent_merge]
    cases ht : τ x
    · simp [W, ht, bondTest]
    · simp only [W, ht, Bool.not_true, and_self, ↓reduceIte]
      congr 1
      exact bondTest_local _ _ _ fun _ hi => ite_eq_right (Finset.mem_sdiff.mp hi).2

end UniqueCFT.Erasure

end
