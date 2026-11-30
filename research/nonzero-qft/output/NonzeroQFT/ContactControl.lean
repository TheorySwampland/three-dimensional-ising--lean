module

public import NonzeroQFT.OSJointConvergence
public import NonzeroQFT.OSGrowth

/-! Passing small coincidence-neighborhood mass from lattice tuples to joint distributions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped Topology

/-- On each compact coordinate box, bounded joint tests supported close to the
coincidence diagonals have uniformly small distributional pairing. -/
def NoDiagonalMass (M : MomentDistribution) : Prop :=
  ∀ (n R : ℕ) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (f : Test 2 n) (B : ℝ),
    0 ≤ B → (∀ x, ‖f x‖ ≤ B) →
    (∀ x, f x ≠ 0 → (∀ i, ‖x i‖ ≤ (R : ℝ)) ∧
      ∃ i l, i ≠ l ∧ dist (x i) (x l) ≤ δ) → ‖M n f‖ ≤ ε * B

/-- A finite-set bound on the total variation of the normalized insertion weights controls
a test supported on those tuples. The series is the one defining the cutoff joint moment. -/
private theorem cutoff_bound_of_local_mass (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a) {n : ℕ}
    (P : Config 2 n → Prop) (ε : ℝ)
    (h : ∀ A : Finset (Fin n → Site),
      (∀ z ∈ A, P (fun i => latticePoint a (z i))) →
        ∑ z ∈ A, ‖cutoffSpinCorrelation ν p a z‖ ≤ ε)
    (f : Test 2 n) (B : ℝ) (hB : 0 ≤ B) (hfB : ∀ x, ‖f x‖ ≤ B) (hf : ∀ x, f x ≠ 0 → P x) :
    ‖cutoffJointMoment ν p a n f‖ ≤ ε * B := by
  classical
  let X (z : Fin n → Site) := fun i => latticePoint a (z i)
  let c (z : Fin n → Site) := cutoffSpinCorrelation ν p a z
  let v (z : Fin n → Site) := (c z : ℂ) * f (X z)
  have hs : HasSum v (cutoffJointMoment ν p a n f) :=
    hasSum_cutoffSpinCorrelation ν p a f (summable_norm_joint_latticePoint ha n f)
  apply le_of_tendsto' hs.norm
  intro A
  let S := A.filter fun z => f (X z) ≠ 0
  have hrestrict : ∑ z ∈ A, v z = ∑ z ∈ S, v z := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have heq : f (X z) = 0 := by simpa only [S, Finset.mem_filter, hz, true_and, not_not] using hn
    simp [v, heq]
  change ‖∑ z ∈ A, v z‖ ≤ _
  rw [hrestrict]
  calc
    _ ≤ ∑ z ∈ S, ‖v z‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ S, ‖c z‖ * B := by
      apply Finset.sum_le_sum
      intro z _
      simp only [v, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hfB _) (norm_nonneg _)
    _ = (∑ z ∈ S, ‖c z‖) * B := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (h S fun z hz => hf _ (Finset.mem_filter.mp hz).2) hB

/-- Every joint limiting functional on a refining filter inherits small mass
near collision diagonals from the actual same-mesh lattice correlations. -/
theorem CutoffJointConvergenceAlong.noDiagonalMass {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution} {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν p a M l) (hle : l ≤ atTop) (ha : ∀ j, 0 < a j)
    (h : ∀ (n R : ℕ) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop,
      ∀ A : Finset (Fin n → Site), (∀ z ∈ A, (∀ i, ‖latticePoint (a j) (z i)‖ ≤ (R : ℝ)) ∧
        ∃ i k, i ≠ k ∧ dist (latticePoint (a j) (z i)) (latticePoint (a j) (z k)) ≤ δ) →
          ∑ z ∈ A, ‖cutoffSpinCorrelation ν p (a j) z‖ < ε) :
    NoDiagonalMass M := by
  intro n R ε hε
  obtain ⟨δ, hδ, hj⟩ := h n R ε hε
  refine ⟨δ, hδ, fun f B hB hfB hf => le_of_tendsto (hc n f).norm ?_⟩
  filter_upwards [hj.filter_mono hle] with j hj
  apply cutoff_bound_of_local_mass ν p (ha j)
    (fun x => (∀ i, ‖x i‖ ≤ (R : ℝ)) ∧ ∃ i k, i ≠ k ∧ dist (x i) (x k) ≤ δ) ε _ f B hB hfB hf
  exact fun A hA => (hj A hA).le

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
