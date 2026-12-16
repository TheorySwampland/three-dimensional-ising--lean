module

public import UniqueCFT.Entropy.Mutual.Exterior
public import UniqueCFT.Entropy.Mutual.Compact
public import UniqueCFT.Lattice.PlaneConvergence

/-! Moving from free cubic boxes to the critical Ising plane.
For fixed separated regions the full product domination passes to the
limit. For a growing exterior only the information bound is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Mutual Filter QFTModel.Ising3D
open scoped Topology

variable (ν : CriticalState) {s t : Finset PlaneSite} {C : ℝ}

theorem tendsto_planeBoxJoint (hd : Disjoint s t) :
    Tendsto (fun n => finiteJoint (planeBoxLaw n) (planeBox n) hd) atTop
      (𝓝 (localJoint (planeLaw ν) hd)) := by
  let e := split hd rfl
  have hc : Continuous (fun M : Matrix (Pattern (s ∪ t)) (Pattern (s ∪ t)) ℝ =>
      Matrix.reindex e e M) := continuous_id.matrix_reindex e e
  exact (hc.tendsto _).comp (tendsto_planeBoxDensity ν (s ∪ t))

theorem planeJoint_productBound (hd : Disjoint s t)
    (h : ∀ᶠ n in atTop, ProductBound (finiteJoint (planeBoxLaw n) (planeBox n) hd) C) :
    ProductBound (localJoint (planeLaw ν) hd) C :=
  ProductBound.of_tendsto (tendsto_planeBoxJoint ν hd) tendsto_const_nhds h

theorem planeCmi_le_of_productBound (hd : Disjoint s t)
    (h : ∀ᶠ n in atTop, ProductBound (finiteJoint (planeBoxLaw n) (planeBox n) hd) C) :
    cmi (planeEntropy ν) s ∅ t ≤ Real.log C :=
  cmi_regionEntropy_le_log (planeLaw ν) hd (planeJoint_productBound ν hd h)

theorem planeEntropy_le_of_productBound (hst : s ⊆ t)
    (h : ∀ᶠ n in atTop, ProductBound (exteriorJoint (planeBoxLaw n) (planeBox n) hst) C) :
    planeEntropy ν s ≤ Real.log C / 2 + (t \ s).card * Real.log 2 :=
  regionEntropy_le_of_product_limit (planeLaw ν) planeBoxLaw planeBox hst tendsto_planeBox
    (tendsto_planeBoxExterior ν hst) h

end UniqueCFT
end
