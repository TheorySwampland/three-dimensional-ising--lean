module

public import NonGaussianQFT.Current.Basic

/-! The weight of a prescribed component, with the current restricted to the
induced subgraph of that component. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- A single current on `S` whose component at `x` fills `S`. -/
def singleBlock (S : Finset V) (x : V) (p : Source V) : ℝ :=
  ∑ n, g.mass S p n * (if g.cluster (occupied n) x = S then (1 : ℝ) else 0)

/-- Two currents on `S` whose joint component at `x` fills `S`. -/
def doubleBlock (S : Finset V) (x : V) (p q : Source V) : ℝ :=
  g.two S p q (fun n m => if g.cluster (occupied n ∪ occupied m) x = S then 1 else 0)

theorem singleBlock_nonneg (S : Finset V) (x : V) (p : Source V) :
    0 ≤ g.singleBlock S x p := by
  refine Finset.sum_nonneg fun n _ => mul_nonneg (g.mass_nonneg _ _ _) ?_
  split <;> norm_num

theorem doubleBlock_nonneg (S : Finset V) (x : V) (p q : Source V) :
    0 ≤ g.doubleBlock S x p q := by
  refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) ?_
  dsimp only
  split <;> norm_num

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
