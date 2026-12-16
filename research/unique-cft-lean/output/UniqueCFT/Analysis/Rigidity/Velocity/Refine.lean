module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Admissible positive velocities and their successive refinements.
Each refinement retains a velocity only when it has a compatible
partner at every point of the prescribed set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def body (F : E → ℝ) (C : ℝ) (x : E) : Set E :=
  {u | ‖u‖ ≤ C*‖x‖ ∧ ‖x‖^2 ≤ ⟪x,u⟫ ∧ 0 ≤ fderiv ℝ F x u}

def link (C : ℝ) (x y u v : E) : Prop :=
  ‖y-x‖^2 ≤ ⟪y-x,v-u⟫ ∧ ‖v-u‖ ≤ C*‖y-x‖

def refine (S : Set E) (C : ℝ) : ℕ → (E → Set E) → E → Set E
  | 0, K, x => K x
  | k+1, K, x => {u ∈ refine S C k K x |
      ∀ y ∈ S, ∃ v ∈ refine S C k K y, link C x y u v}

variable {S : Set E} {C : ℝ} {K : E → Set E} {x y u v : E}

theorem link.symm (h : link C x y u v) : link C y x v u := by
  unfold link
  rw [← neg_sub y x,← neg_sub v u,norm_neg,norm_neg,inner_neg_left,inner_neg_right,neg_neg]
  exact h

theorem link.refl (C : ℝ) (x u : E) : link C x x u u := by simp [link]

theorem refine_step (k : ℕ) : refine S C (k+1) K x ⊆ refine S C k K x :=
  fun _ h => h.1

theorem refine_anti {j k : ℕ} (h : j ≤ k) : refine S C k K x ⊆ refine S C j K x := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact (refine_step n).trans ih

theorem refine_subset (k : ℕ) : refine S C k K x ⊆ K x :=
  refine_anti (Nat.zero_le k)

end UniqueCFT.Rigidity.Velocity
end
