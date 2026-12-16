module

public import UniqueCFT.Entropy.Mutual.Limit
public import UniqueCFT.Entropy.PlaneFinite

/-! Joint states of disjoint regions in the square-root spin state.
The finite-volume formula uses the actual complement inside the box.
The limiting formula only uses partial trace consistency. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder
open MeasureTheory

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
  (U : Finset ι) {s t : Finset ι}

/-- Joint density of the two regions in the limiting plane state. -/
def localJoint (hd : Disjoint s t) : Matrix (Pattern s × Pattern t) (Pattern s × Pattern t) ℝ :=
  Matrix.reindex (split hd rfl) (split hd rfl) (localState ν (s ∪ t))

/-- Joint density obtained from the square-root state in volume `U`. -/
def finiteJoint (hd : Disjoint s t) : Matrix (Pattern s × Pattern t) (Pattern s × Pattern t) ℝ :=
  Matrix.reindex (split hd rfl) (split hd rfl) (reduction ν (s ∪ t) (U \ (s ∪ t)))

theorem localJoint_posSemidef (hd : Disjoint s t) : (localJoint ν hd).PosSemidef :=
  (localState_posSemidef ν _).submatrix (split hd rfl).symm

theorem finiteJoint_posSemidef (hd : Disjoint s t) : (finiteJoint ν U hd).PosSemidef :=
  (reduction_posSemidef ν _ _).submatrix (split hd rfl).symm

@[simp] theorem trace_localJoint (hd : Disjoint s t) : (localJoint ν hd).trace = 1 := by
  rw [localJoint, trace_reindex, localState_trace]

@[simp] theorem trace_finiteJoint (hd : Disjoint s t) : (finiteJoint ν U hd).trace = 1 := by
  rw [finiteJoint, trace_reindex, reduction_trace]

theorem traceRight_localJoint (hd : Disjoint s t) :
    traceRight (localJoint ν hd) = localState ν s :=
  traceRight_localState ν hd rfl

theorem traceLeft_localJoint (hd : Disjoint s t) :
    traceLeft (localJoint ν hd) = localState ν t :=
  traceLeft_localState ν hd rfl

theorem traceRight_finiteJoint (hd : Disjoint s t) (hu : s ∪ t ⊆ U) :
    traceRight (finiteJoint ν U hd) = reduction ν s (U \ s) := by
  ext x y
  exact (reduction_marginal ν hd rfl hu x y).symm

theorem traceLeft_finiteJoint (hd : Disjoint s t) (hu : s ∪ t ⊆ U) :
    traceLeft (finiteJoint ν U hd) = reduction ν t (U \ t) := by
  ext x y
  rw [reduction_marginal ν hd.symm (Finset.union_comm t s) hu x y]
  simp only [traceLeft_apply, finiteJoint, reindex_apply, submatrix_apply, split_symm_swap hd rfl]

theorem product_localJoint (hd : Disjoint s t) :
    product (localJoint ν hd) = localState ν s ⊗ₖ localState ν t := by
  rw [product, traceRight_localJoint, traceLeft_localJoint]

theorem product_finiteJoint (hd : Disjoint s t) (hu : s ∪ t ⊆ U) :
    product (finiteJoint ν U hd) = reduction ν s (U \ s) ⊗ₖ reduction ν t (U \ t) := by
  rw [product, traceRight_finiteJoint ν U hd hu, traceLeft_finiteJoint ν U hd hu]

theorem cmi_regionEntropy_eq_info (hd : Disjoint s t) :
    cmi (regionEntropy ν) s ∅ t = info (localJoint ν hd) := by
  simp only [cmi, Finset.union_empty, Finset.empty_union, regionEntropy_empty, sub_zero]
  rw [info, traceRight_localJoint, traceLeft_localJoint, localJoint, entropy_reindex]
  rfl

theorem cmi_finiteEntropy_eq_info (hd : Disjoint s t) (hu : s ∪ t ⊆ U) :
    cmi (finiteEntropy ν U) s ∅ t = info (finiteJoint ν U hd) := by
  simp only [cmi, Finset.union_empty, Finset.empty_union, finiteEntropy_empty, sub_zero]
  rw [info, traceRight_finiteJoint ν U hd hu, traceLeft_finiteJoint ν U hd hu, finiteJoint,
    entropy_reindex]
  rfl

theorem cmi_regionEntropy_le_log (hd : Disjoint s t) {C : ℝ}
    (h : ProductBound (localJoint ν hd) C) :
    cmi (regionEntropy ν) s ∅ t ≤ Real.log C := by
  rw [cmi_regionEntropy_eq_info ν hd]
  exact h.info_le (localJoint_posSemidef ν hd) (trace_localJoint ν hd)

theorem cmi_finiteEntropy_le_log (hd : Disjoint s t) (hu : s ∪ t ⊆ U) {C : ℝ}
    (h : ProductBound (finiteJoint ν U hd) C) :
    cmi (finiteEntropy ν U) s ∅ t ≤ Real.log C := by
  rw [cmi_finiteEntropy_eq_info ν U hd hu]
  exact h.info_le (finiteJoint_posSemidef ν U hd) (trace_finiteJoint ν U hd)

end UniqueCFT.Entropy.Mutual
end
