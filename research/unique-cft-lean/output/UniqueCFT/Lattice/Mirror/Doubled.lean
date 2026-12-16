module

public import NonGaussianQFT.Fold.GlueAction
public import IsingI.PositiveCurrent.Agree
public import IsingI.PositiveCurrent.Zero

/-! Zero-field weights on the two sectors of a site reflection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The half-graph has half the original strength on the mirror itself.
Doubling restores the plane bonds and doubles the other bonds. -/
def doubled (g : Graph V E) : Graph V E where
  left := g.left
  right := g.right
  coupling e := 2 * g.coupling e
  nonneg e := mul_nonneg (by norm_num) (g.nonneg e)

/-- Partition function with the independent spins normalized to have mass one. -/
def partition (g : Graph V E) (D : Finset V) := g.Z D 0

/-- The unnormalized zero-field spin density relative to independent fair spins. -/
def weight (g : Graph V E) (D : Finset V) (σ : V → Bool) := Real.exp (g.action D σ)

variable (g : Graph V E) (D : Finset V)

omit [Fintype V] [DecidableEq E] in
theorem weight_local (σ τ : V → Bool) (h : ∀ v ∈ D, σ v = τ v) :
    weight g D σ = weight g D τ := by
  unfold weight action
  congr 1
  exact Finset.sum_congr rfl fun e he => by
    rw [h _ (g.mem_edges.mp he).1, h _ (g.mem_edges.mp he).2]

omit [Fintype V] [DecidableEq E] in
theorem weight_eq : weight g D = g.fieldWeight D 0 1 0 := by
  funext σ
  simp only [weight, action, fieldWeight, one_mul, zero_mul, add_zero, mul_assoc,
    FiniteSpin.sign, DSS.sgn]

omit [Fintype V] [DecidableEq E] in
theorem doubled_weight_eq : weight (doubled g) D = g.fieldWeight D 0 2 0 := by
  rw [weight_eq]
  funext σ
  simp only [fieldWeight, one_mul]
  rfl

theorem spinAvg_weight : spinAvg (weight g D) = partition g D := by
  rw [weight_eq, zeroPartition, partition]

theorem spinAvg_pair (i j : V) (hi : i ∈ D) (hj : j ∈ D) :
    spinAvg (fun σ => weight g D σ * (DSS.sgn (σ i) * DSS.sgn (σ j))) =
      partition g D * g.corr D i j := by
  rw [weight_eq, zeroPair _ _ _ _ _ hi hj, zeroPartition, partition]

theorem doubled_partition : partition (doubled g) = g.repMoment 0 0 0 := by
  funext S
  rw [← spinAvg_weight, doubled_weight_eq]
  simp only [repMoment, mul_zero, pow_zero, mul_one]

/-- Two independent copies of the undoubled system select an agreement
set with the indicated convolution weights. A pair supported on the
disagreement set recovers half the original two-point function. -/
theorem doubled_pair (i j : V) :
    2 * conv (partition (doubled g)) (g.repPair 0 i j) D =
      conv (partition (doubled g)) (partition (doubled g)) D * g.domainCorr i j D := by
  rw [doubled_partition]
  exact (g.replicaIdentity 0).pair i j D

end UniqueCFT.Mirror
end
