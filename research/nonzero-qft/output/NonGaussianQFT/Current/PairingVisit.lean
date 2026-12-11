module

public import NonGaussianQFT.Current.Connectivity
public import NonGaussianQFT.Current.Trial
public import NonGaussianQFT.Current.Switch

/-! Switching identities for visits of a complete current component. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- The mass of a constant observable factors even in sectors of zero mass. -/
theorem two_const_one (D : Finset V) (p q : Source V) :
    g.two D p q (fun _ _ => 1) = g.Z D p * g.Z D q := by
  unfold two Z
  rw [Finset.sum_mul]
  simp only [mul_one, Finset.mul_sum]

/-- Switch a pair of labels from the first current to the second, then exchange
the two colors. In the resulting sector the connection is automatic. -/
theorem two_pair (D : Finset V) (x y : V) (p : Source V) (F : Finset E → ℝ) :
    g.two D (pair x y + p) 0 (fun n m =>
      if y ∈ g.root x n m then F (occupied n ∪ occupied m) else 0) =
    g.two D (pair x y) p (fun n m => F (occupied n ∪ occupied m)) := by
  have hs := g.two_switch D (pair x y + p) 0 ∅ x y (fun n m => F (occupied n ∪ occupied m))
    (fun _ _ _ _ he _ _ => congrArg F he)
  have hp : pair x y + p + pair x y = p := by
    rw [add_comm (pair x y) p, add_assoc, pair_add_self, add_zero]
  simp only [Finset.sdiff_empty, hp, zero_add] at hs
  simp only [root, mem_cluster]
  rw [hs]
  unfold two
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  dsimp only
  by_cases hn : g.source n = pair x y
  · have hxy := (g.linked_of_source hn).mono (Finset.subset_union_left (s₂ := occupied m))
    rw [Finset.union_comm (occupied m), ite_eq_left hxy, mul_comm (g.mass D p m)]
  · simp [mass, hn]

/-- A visit of the complete component at a prescribed site splits its source
pair into two pairs, preserving every observable of the occupied union. -/
theorem two_visit (D : Finset V) (a b x : V) (F : Finset E → ℝ) :
    g.two D (pair a b) 0 (fun n m =>
      if x ∈ g.root a n m then F (occupied n ∪ occupied m) else 0) =
    g.two D (pair a x) (pair x b) (fun n m => F (occupied n ∪ occupied m)) := by
  simpa only [pair_add] using g.two_pair D a x (pair x b) F

/-- Exact first moment of the complete component's site indicator. -/
theorem one_visit (D : Finset V) (a b x : V) :
    g.two D (pair a b) 0 (fun n m => if x ∈ g.root a n m then 1 else 0) =
    g.Z D (pair a x) * g.Z D (pair x b) :=
  (g.two_visit D a b x (fun _ => 1)).trans (g.two_const_one D _ _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
