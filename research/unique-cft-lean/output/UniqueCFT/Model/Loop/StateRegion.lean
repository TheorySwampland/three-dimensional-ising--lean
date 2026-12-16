module

public import UniqueCFT.Model.Loop.GateWindow
public import UniqueCFT.Lattice.Curve.State
import Mathlib.Analysis.Normed.MulAction

/-! All the discrete choices at one line cut give bounded windows.
The auxiliary classical marking has only three possible forms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set Metric Narrow Bornology

variable {p : LineCut} {g : Gate} {C : Bool → Set ℂ}

theorem Portion.region (s : Portion) (h : g.Bounded) (i : Bool) :
    Region (s.area g i) := by
  cases s
  · exact Region.empty
  · exact h.near i
  · exact h.far i
  · exact h.rest i
  · exact h.wing i
  exact (h.rest i).union (h.cut i)

theorem State.region (s : State) (h : g.Bounded) : Region (s.area g) := by
  have hh : Region (if s.joint then g.joint else ∅) := by
    split
    · exact h.joint
    exact Region.empty
  exact (hh.union (s.left.region h false)).union (s.right.region h true)

theorem CoverChoice.regular (v : CoverChoice) (h : ∀ i, Region (C i)) : Region (v.region C) := by
  cases v
  · exact Region.empty
  · exact h false
  exact (h false).union (h true)

theorem CoverChoice.preimage (v : CoverChoice) (C : Bool → Set ℂ) (k : ℝ) :
    v.region (fun i => (fun z => k • z) ⁻¹' C i) =
      (fun z => k • z) ⁻¹' v.region C := by
  cases v <;> rfl

theorem State.protected (s : State) (p : LineCut) (C : Bool → Set ℂ) :
    s.area (p.gateWith C).inner = s.area p.gate.inner := by
  have h (q : Portion) (i : Bool) :
      q.area (p.gateWith C).inner i = q.area p.gate.inner i := by cases q <;> rfl
  rw [area,area,h,h]
  rfl

theorem Valid.bounded (h : p.Valid) (hg : p.gate.Regions) : p.gate.inner.Bounded := by
  refine ⟨hg.inner,p.gate.open_inner,fun i => ?_⟩
  apply (isBounded_closedBall (x := (0:ℂ)) (r := p.R)).subset
  intro z hz
  have hm : z ∈ p.wing i := interior_subset hz
  exact mem_closedBall_zero_iff.mpr (h.support_le hm.1)

end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
