module

public import UniqueCFT.Lattice.Report.Speed.Relocate
public import UniqueCFT.Lattice.Report.ReverseResponse

/-! Uniform decay of translated readings passes to the closure
of the realized steps by continuity at each output table. The
formulas at actual samples agree with their finite-trial limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial Response.Block
open scoped Classical

variable {A : Type} {C r : ℝ}

theorem Projection.Decay.of_closure {X : Type*} [TopologicalSpace X] {S : Set X} {u : X}
    {f : X → (Site → A) → ℝ} (hu : u ∈ closure S)
    (hc : ∀ x, ContinuousOn (fun v => f v x) (closure S))
    (hd : ∀ v ∈ S, Projection.Decay r C (f v)) : Projection.Decay r C (f u) := by
  obtain ⟨v,hv⟩ := closure_nonempty_iff.mp (show (closure S).Nonempty from ⟨u,hu⟩)
  have h := hd v hv
  refine ⟨h.pos,h.lt,h.nonneg,?_,?_⟩
  · intro x
    exact ContinuousWithinAt.closure_le hu ((hc x u hu).abs.mono subset_closure)
      continuousWithinAt_const (fun y hy => (hd y hy).bound x)
  intro m x y hxy
  exact ContinuousWithinAt.closure_le hu
    (((hc x u hu).sub (hc y u hu)).abs.mono subset_closure) continuousWithinAt_const
    (fun z hz => (hd z hz).vary m x y hxy)

namespace Radial.Step.Realized

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {W : Allowed P s} {Y : Allowed P (s*n)} (hy : D.Realized W Y)

include hy

theorem fine_reverse (h : Space P.menu.A) (k : Index n) :
    D.reverse (W.radial w a) (source w a h k.val) =
      W.reverse D.positive (D.gain (W.radial w a)) D.slot a (source w a h k.val) :=
  funext fun x => hy.reverse_eq x (source_boxBound w a h k.val (cell_subset n k.property))

theorem rule_reverse (h : Space P.menu.A) :
    (fun x => D.reverse (W.radial w a) (D.response x (W.radial w a) h 0) x) =
      fun x => W.reverse D.positive (D.gain (W.radial w a)) D.slot a
        (D.response x (W.radial w a) h 0) x := by
  funext x
  have : Nonempty P.menu.A := ⟨a⟩
  obtain ⟨_,hf⟩ := (D.response_reads x (W.radial w a) h 0).boxBound w
  exact hy.reverse_eq x hf

end Radial.Step.Realized
end UniqueCFT.Report
end
