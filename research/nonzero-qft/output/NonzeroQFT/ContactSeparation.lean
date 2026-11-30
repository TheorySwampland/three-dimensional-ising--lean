module

public import ConstructiveQFT.OsterwalderSchraderAxiom.ScalarField

/-! Open and closed separation bounds for finite configurations. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- Configurations in which every distinct pair of labels is separated by more than `r`. -/
def separationOpen (n : ℕ) (r : ℝ) : Set (Config 2 n) :=
  {x | ∀ i j : Fin n, i ≠ j → r < ‖x i - x j‖}

/-- Configurations in which every distinct pair of labels is separated by at least `r`. -/
def separationClosed (n : ℕ) (r : ℝ) : Set (Config 2 n) :=
  {x | ∀ i j : Fin n, i ≠ j → r ≤ ‖x i - x j‖}

theorem isOpen_separationOpen (n : ℕ) (r : ℝ) : IsOpen (separationOpen n r) := by
  simp only [separationOpen, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  exact isOpen_iInter_of_finite fun _ : i ≠ j =>
    isOpen_lt continuous_const (((continuous_apply i).sub (continuous_apply j)).norm)

theorem isClosed_separationClosed (n : ℕ) (r : ℝ) : IsClosed (separationClosed n r) := by
  simp only [separationClosed, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  exact isClosed_iInter fun _ : i ≠ j =>
    isClosed_le continuous_const (((continuous_apply i).sub (continuous_apply j)).norm)

theorem closure_separationOpen_subset (n : ℕ) (r : ℝ) :
    closure (separationOpen n r) ⊆ separationClosed n r := by
  refine closure_minimal ?_ (isClosed_separationClosed n r)
  intro x hx i j hij
  exact (hx i j hij).le

theorem disjoint_separationClosed_coincidenceLocus (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Disjoint (separationClosed n r) (coincidenceLocus 2 n) := by
  rw [Set.disjoint_left]
  intro x hx hcollision
  obtain ⟨i, j, hij, heq⟩ := hcollision
  have hbound := hx i j hij
  rw [heq, sub_self, norm_zero] at hbound
  exact hr.not_ge hbound

end ConstructiveQFT.Model.Ising3D.ScalingLimit
