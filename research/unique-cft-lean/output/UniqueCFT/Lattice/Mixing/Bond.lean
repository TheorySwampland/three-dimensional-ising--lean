module

public import IsingI.PositiveCurrent.Basic
public import NonGaussianQFT.Current.Connectivity

/-!
# Free random-cluster weights

Let `B` be the set of open edges. The closed-edge and open-edge factors
are `exp (-J)` and `2 sinh J`. Averaging the alignment constraint against
fair spins makes the total bond weight equal the vacuum current sum.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- The spins are constant on each component of the open edges. -/
def fkAligned (B : Finset E) (σ : V → Bool) : Prop :=
  ∀ e ∈ B, σ (g.left e) = σ (g.right e)

/-- The product of open and closed edge factors on the induced graph. -/
def fkBond (D : Finset V) (B : Finset E) : ℝ :=
  ∏ e ∈ g.edges D, if e ∈ B then 2 * Real.sinh (g.coupling e)
    else Real.exp (-g.coupling e)

/-- Unnormalized free random-cluster mass on subsets of `g.edges D`. -/
def fkMass (D : Finset V) (B : Finset E) : ℝ :=
  fkBond g D B * Graph.spinAvg (fun σ => if fkAligned g B σ then 1 else 0)

/-- Some component intersects both sets. -/
def fkConnects (U W : Finset V) (B : Finset E) : Prop :=
  ∃ x ∈ U, ∃ y ∈ W, g.Linked B x y

/-- Free random-cluster probability that the two sets share a component. -/
def fkConnection (D U W : Finset V) : ℝ :=
  (∑ B ∈ (g.edges D).powerset, if fkConnects g U W B then fkMass g D B else 0) /
    g.Z D 0

omit [Fintype V] in
lemma fkBond_nonneg (D : Finset V) (B : Finset E) : 0 ≤ fkBond g D B := by
  refine Finset.prod_nonneg fun e _ => ?_
  split
  · exact mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (g.nonneg e))
  · exact (Real.exp_pos _).le

lemma fkMass_nonneg (D : Finset V) (B : Finset E) : 0 ≤ fkMass g D B := by
  apply mul_nonneg (fkBond_nonneg g D B)
  unfold Graph.spinAvg
  refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (by positivity)
  split <;> norm_num

lemma fkConnection_nonneg (D U W : Finset V) : 0 ≤ fkConnection g D U W := by
  refine div_nonneg (Finset.sum_nonneg fun B _ => ?_) (g.Z_pos D).le
  split
  · exact fkMass_nonneg g D B
  · exact le_rfl

omit [Fintype V] [DecidableEq E] in
lemma fkConnects_mono (U W : Finset V) : Monotone (fkConnects g U W) := by
  rintro B B' h ⟨x, hx, y, hy, hxy⟩
  exact ⟨x, hx, y, hy, hxy.mono h⟩

end UniqueCFT.Mixing

end
