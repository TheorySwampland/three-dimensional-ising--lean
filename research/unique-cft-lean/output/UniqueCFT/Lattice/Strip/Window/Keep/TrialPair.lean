module

public import UniqueCFT.Lattice.Strip.Window.Keep.Definition
public import UniqueCFT.Entropy.MatrixRecordRestriction
public import UniqueCFT.Entropy.Kosaki.Quadratic

/-!
# Trace tests after adjoining unused sites

The same permutation realizes extension by the identity and restriction
by partial trace. In particular both quadratic tests are preserved
exactly, including the one evaluated on the product of the marginals.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Keep

open Entropy Kosaki Mutual Matrix QFTModel.Ising3D
open scoped Kronecker Matrix.Norms.L2Operator

variable {p q : Pair} (ha : p.first ⊆ q.first) (hb : p.second ⊆ q.second)

theorem trial_norm_le (X : Table p) : ‖lift ha hb X‖ ≤ ‖X‖ :=
  Mutual.norm_lift_le (regroup (subsetSplit ha) (subsetSplit hb)) X

theorem trial_transpose (X : Table p) : (lift ha hb X)ᵀ = lift ha hb Xᵀ := by
  unfold lift
  rw [transpose_reindex,← kroneckerMap_transpose,transpose_one]

theorem trial_mul (X Y : Table p) : lift ha hb X * lift ha hb Y = lift ha hb (X * Y) := by
  simp only [lift,reindex_apply,submatrix_mul_equiv,← mul_kronecker_mul,Matrix.one_mul]

theorem trial_trace (ρ : Table q) (X : Table p) :
    (ρ * lift ha hb X).trace =
      (restrictBoth (subsetSplit ha) (subsetSplit hb) ρ * X).trace := by
  rw [restrictBoth,← trace_mul_kronecker_one,trace_reindex_mul]
  rfl

variable (ν : CriticalState) {V : Finset PlaneSite}
    (hV : q.first ∪ q.second ⊆ V)

include hV

theorem trial_linear (X : Table p) :
    (q.restricted ν V * lift ha hb X).trace = (p.restricted ν V * X).trace := by
  rw [trial_trace,Pair.restricted,restrictBoth_finiteJoint _ _ ha hb hV]
  rfl

theorem trial_domain (X Y : Table p) :
    domainPair (q.restricted ν V) (lift ha hb X) (lift ha hb Y) =
      domainPair (p.restricted ν V) X Y := by
  rw [domainPair,domainPair,trial_transpose,trial_mul,trial_linear _ _ _ hV]

theorem trial_range (X Y : Table p) :
    rangePair (product (q.restricted ν V)) (lift ha hb X) (lift ha hb Y) =
      rangePair (product (p.restricted ν V)) X Y := by
  rw [rangePair,rangePair,trial_transpose,trial_mul,trial_trace,← product_restrictBoth,
    Pair.restricted,restrictBoth_finiteJoint _ _ ha hb hV]
  rfl

end UniqueCFT.StripWindow.Keep
end
