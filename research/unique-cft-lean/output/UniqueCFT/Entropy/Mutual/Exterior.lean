module

public import UniqueCFT.Entropy.Mutual.Plane

/-! An entropy bound from uniform exterior product domination.

The exterior grows with each volume. Purity and convergence are used
only for the three fixed regions in the finite-volume identity. The
dominating factors are allowed to change with the volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder
open MeasureTheory Filter
open scoped Topology

variable {ι α : Type*} [DecidableEq ι] {s t : Finset ι}
  {l : Filter α} [l.NeBot] {C L : ℝ}

/-- Joint density of a fixed region and the complement of its buffer in `U`. -/
def exteriorJoint (ν : ProbabilityMeasure (ι → Bool)) (U : Finset ι) (hst : s ⊆ t) :=
  finiteJoint ν U (show Disjoint s (U \ t) from disjoint_sdiff_self_right.mono_left hst)

theorem cmi_exterior_le_log (ν : ProbabilityMeasure (ι → Bool)) (U : Finset ι)
    (hst : s ⊆ t) (htU : t ⊆ U) (hdom : ProductBound (exteriorJoint ν U hst) C) :
    cmi (finiteEntropy ν U) s ∅ (U \ t) ≤ Real.log C :=
  cmi_finiteEntropy_le_log ν U (disjoint_sdiff_self_right.mono_left hst)
    (Finset.union_subset (hst.trans htU) Finset.sdiff_subset) hdom

theorem exterior_limit_le_log (ν : α → ProbabilityMeasure (ι → Bool)) (U : α → Finset ι)
    (hst : s ⊆ t) (hU : Tendsto U l atTop)
    (hlim : Tendsto (fun i => cmi (finiteEntropy (ν i) (U i)) s ∅ (U i \ t)) l (𝓝 L))
    (hdom : ∀ᶠ i in l, ProductBound (exteriorJoint (ν i) (U i) hst) C) :
    L ≤ Real.log C := by
  apply le_of_tendsto hlim
  filter_upwards [hU.eventually (eventually_ge_atTop t), hdom] with i hi hd
  exact cmi_exterior_le_log (ν i) (U i) hst hi hd

theorem regionEntropy_le_of_product_limit (ν : ProbabilityMeasure (ι → Bool))
    (ν' : α → ProbabilityMeasure (ι → Bool)) (U : α → Finset ι)
    (hst : s ⊆ t) (hU : Tendsto U l atTop)
    (hlim : Tendsto (fun i => cmi (finiteEntropy (ν' i) (U i)) s ∅ (U i \ t)) l
      (𝓝 (regionEntropy ν s + regionEntropy ν t - regionEntropy ν (t \ s))))
    (hdom : ∀ᶠ i in l, ProductBound (exteriorJoint (ν' i) (U i) hst) C) :
    regionEntropy ν s ≤ Real.log C / 2 + (t \ s).card * Real.log 2 :=
  regionEntropy_le_of_exterior ν hst (exterior_limit_le_log ν' U hst hU hlim hdom)

theorem regionEntropy_le_of_product (ν : ProbabilityMeasure (ι → Bool))
    (ν' : α → ProbabilityMeasure (ι → Bool)) (U : α → Finset ι)
    (hst : s ⊆ t) (hU : Tendsto U l atTop)
    (hlim : ∀ A, Tendsto (fun i => finiteEntropy (ν' i) (U i) A) l (𝓝 (regionEntropy ν A)))
    (hdom : ∀ᶠ i in l, ProductBound (exteriorJoint (ν' i) (U i) hst) C) :
    regionEntropy ν s ≤ Real.log C / 2 + (t \ s).card * Real.log 2 :=
  regionEntropy_le_of_product_limit ν ν' U hst hU
    (tendsto_exterior_of_finiteEntropy ν ν' U hU hst hlim) hdom

end UniqueCFT.Entropy.Mutual
end
