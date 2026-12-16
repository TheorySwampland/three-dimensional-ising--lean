module

public import UniqueCFT.Lattice.Report.Null.Relabel
public import UniqueCFT.Lattice.Report.Lift.Encoded
public import UniqueCFT.Lattice.Report.Speed.Flip

/-! Invariance of the cylinder masses implies invariance of every
difference of readings. The arbitrary reference letter cancels
before passing to the infinite-volume radial reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Lift Radial Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {K : Kernel P.menu.A} {w : Weight} {a : P.menu.A} {u : Space P.menu.A}

theorem Lift.Encodes.read_delta (h : Encodes P μ K w a u) (x : Site → P.menu.A)
    (b c : P.menu.A) :
    Tendsto (fun j => Real.log (Projection.mass μ K (box j) (Function.update x 0 b)) -
      Real.log (Projection.mass μ K (box j) (Function.update x 0 c))) atTop
      (𝓝 (read w (Function.update x 0 b) u - read w (Function.update x 0 c) u)) := by
  refine ((h.read_limit (Function.update x 0 b)).sub
    (h.read_limit (Function.update x 0 c))).congr fun j => ?_
  simp only [cylinderRatio,surround_box,Function.update_eq_self,Function.update_idem,
    sub_sub_sub_cancel_right]

namespace Null.Relabel

theorem table_zero_change {Y : Type} (r : Relabel Y) (x : Site → Y) (b : Y) :
    Function.update (r.table x) 0 (r.letter b) = r.table (Function.update x 0 b) := by
  funext k
  obtain ⟨i,rfl⟩ := r.site.surjective k
  rw [table_site]
  by_cases hi : i = 0
  · subst i
    rw [site_zero,Function.update_self,Function.update_self]
  have hj : r.site i ≠ 0 := fun he => hi (r.site.injective (he.trans r.site_zero.symm))
  rw [Function.update_of_ne hj,Function.update_of_ne hi,table_site]

theorem symmetric_of_mass (r : Relabel P.menu.A) (h : Encodes P μ K w a u)
    (hm : ∀ x j, Projection.mass μ K (box j) (r.table x) = Projection.mass μ K (box j) x) :
    r.Symmetric w u := by
  intro x b c
  apply tendsto_nhds_unique (h.read_delta (r.table x) (r.letter b) (r.letter c))
  refine (h.read_delta x b c).congr fun j => ?_
  simp only [table_zero_change,hm]

end Null.Relabel
end UniqueCFT.Report
end
