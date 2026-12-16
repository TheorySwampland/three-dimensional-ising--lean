module

public import UniqueCFT.Lattice.Record.Overlap
public import UniqueCFT.Lattice.Mixing.Narrow

/-!
# Classical records control the quantum endpoint

For one shell, the two positive vectors need not be equal. Their
normalized outer products are controlled against all matrix tests by
the reciprocal overlap estimate. The remaining error is the classical
variation of the measured patch against the strip and both shells.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing Entropy Entropy.Mutual
open scoped Classical Matrix.Norms.L2Operator

/-- An L¹ bound for all local finite label pairs, in the already conditioned
Gibbs law. -/
def EventVariation {V : Type} [Fintype V] (J : V → V → ℝ) (g : V → ℝ)
    (K : Finset V) (w : Pattern K) (S T : Finset V) (δ : ℝ) : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (X : (V → Bool) → A) (Y : (V → Bool) → B),
    (∀ a, EventLocal S {σ | X σ = a}) → (∀ b, EventLocal T {σ | Y σ = b}) →
    (∑ a, ∑ b, |pinnedProb J g K w ({σ | X σ = a} ∩ {σ | Y σ = b}) -
      pinnedProb J g K w {σ | X σ = a} * pinnedProb J g K w {σ | Y σ = b}|) ≤ δ

theorem eventVariation_of_cover {V : Type} [Fintype V] {ι : Type*}
    (J : V → V → ℝ) (g : V → ℝ) (K : Finset V) (w : Pattern K) (S T : Finset V)
    (I : Finset ι) (P : ι → Finset V) {ε : ℝ} (he : 0 ≤ ε)
    (hp : ∀ i ∈ I, P i ⊆ S) (hcov : ∀ x ∈ S, ∃ i ∈ I, x ∈ P i)
    (h : ∀ i ∈ I, ∀ f, CrossRatioBound (blockWeight J f (P i) T) (1 + ε)) :
    EventVariation J g K w S T (2 * Real.sqrt I.card * ε) :=
  fun X Y hX hY => pinned_label_l1_of_cover J g K w S T I P he hp hcov h X Y hX hY

variable {n : ℕ} {k U S M E : Finset PlaneSite} {Z : Finset ↥(box n)}
    {B : Screen M E Z Z} {C δ : ℝ}

theorem readingTable_error_le (hk : k ⊆ planeBox n) (p : Pattern k)
    (hS : S ⊆ planeBox n) (hE : E ⊆ planeBox n)
    (h : EventVariation (boxJ n) 0 (planeBlock hk) (planeBlockPattern hk p)
      (planeBlock hS) (shellSupport hE Z) δ) :
    classicalError (readingTable hk p E Z (S := S)) ≤ δ := by
  simp only [classicalError, independentTable, readingTable_row, readingTable_column]
  unfold readingTable
  simp only [boxProb_pinned]
  exact h (readPlane n S) (readShell E Z) (readPlane_local hS) (readShell_local hE Z)

theorem Layout.readRight_test (L : Layout n k U S M) (p : Pattern k)
    (hZ : Z ⊆ upper n) (A : ShellCut L B) (hC : BackgroundBound Z L.ends C)
    (hδ : EventVariation (boxJ n) 0 (planeBlock L.pins) (planeBlockPattern L.pins p)
      (planeBlock L.right_sub) (shellSupport (B.strip.trans L.middle_sub) Z) δ) :
    let ρ := readRight (finiteJoint (planePinnedLaw L.pins p) (planeBox n \ k) L.disjoint)
    ∀ X, |((ρ - product ρ) * X).trace| ≤ C ^ 2 * δ * ‖X‖ := by
  obtain ⟨F⟩ := L.leftFactors p hZ A
  have he := F.readRight_shellState (L.readingTable_labels p hZ B.strip)
  have herr := readingTable_error_le L.pins p L.right_sub (B.strip.trans L.middle_sub) hδ
  dsimp only
  rw [L.joint_eq_shellState p Z, he]
  intro X
  refine (classicalMatrix_test (a := F.firstVector) (b := F.secondVector)
    (fun _ => F.left_unit _) (fun _ => F.left_unit _) F.pair_dot_pos
    (L.left_overlap p F hZ hC) X).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herr (sq_nonneg _)) (norm_nonneg _)

end UniqueCFT.Record
end
