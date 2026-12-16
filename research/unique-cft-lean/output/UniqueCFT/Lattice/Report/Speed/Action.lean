module

public import UniqueCFT.Lattice.Report.Speed.DomainSeries
public import UniqueCFT.Lattice.Report.Vector.Actual

/-! On the true compact domain the linearization is given by two
absolutely convergent sums of conditional averages. The formula also
holds at every limiting fixed point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Filter
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    (B : BlockMap P n w a D.slot D.parameter)
    (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1)
    {u : Space P.menu.A}

set_option synthInstance.maxHeartbeats 100000 in
theorem inputs_eq_domain : D.inputs = B.domain := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ B.compact.isClosed
    rintro _ ⟨s,W,Y,h,rfl⟩
    exact (B.actual (W := W) (Y := Y) h.1 h.2).1
  intro z hz
  have hG := (B.graph _ _).mpr ⟨hz,rfl⟩
  refine closure_minimal ?_ (isClosed_closure.preimage continuous_fst) hG
  intro t ht
  obtain ⟨s,W,Y,h,rfl⟩ := D.sample_is_realized t ht
  exact subset_closure ⟨s,W,Y,h,rfl⟩

include hn hw in
theorem derivative_series (hu : u ∈ B.domain) (h : Space P.menu.A) (x : Site → P.menu.A) :
    read w x (D.derivativeLimit u h) =
      (∑' i, D.fineTerm u x h i) + ∑' i, D.ruleTerm u x h i := by
  have hd : u ∈ D.inputs := by rwa [D.inputs_eq_domain B]
  exact tendsto_nhds_unique (D.derivative_read B hn hw hu h x) (D.domain_series hd hn hw x h)

end UniqueCFT.Report.Radial.Step
end
