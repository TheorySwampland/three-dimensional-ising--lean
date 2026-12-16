module

public import UniqueCFT.Lattice.Report.Null.Relabel
public import UniqueCFT.Lattice.Report.Projection.Parity
public import UniqueCFT.Lattice.Report.Radial.Limit

/-! The reference letter need not be fixed by spin reversal. The
two readings at a common exterior change by the same additive
constant, first on real instruments and then on their closure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial Null
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ}

theorem Allowed.spin_symmetric (W : Allowed P s) (w : Weight) (a : P.menu.A) :
    (Relabel.spin P.menu.flip P.menu.involutive).Symmetric w (W.radial w a) := by
  intro x b c
  change read w (Function.update (P.menu.flip ∘ x) 0 (P.menu.flip b)) (W.radial w a) -
    read w (Function.update (P.menu.flip ∘ x) 0 (P.menu.flip c)) (W.radial w a) = _
  simp only [Allowed.read_radial,← Projection.Recoding.update_turn]
  rw [← Projection.reversal_q W a (Function.update x 0 b),
    ← Projection.reversal_q W a (Function.update x 0 c),
    Function.update_idem,Function.update_idem,sub_sub_sub_cancel_right]

theorem Protocol.spin_symmetric (P : Protocol ν p) {w : Weight} {a : P.menu.A}
    {v : Space P.menu.A} (h : v ∈ P.states w a) :
    (Relabel.spin P.menu.flip P.menu.involutive).Symmetric w v := by
  intro x b c
  let r := Relabel.spin P.menu.flip P.menu.involutive
  let d (x : Site → P.menu.A) (b c : P.menu.A) :=
    read w (Function.update x 0 b) - read w (Function.update x 0 c)
  have hc := isClosed_eq (d (r.table x) (r.letter b) (r.letter c)).continuous
    (d x b c).continuous
  refine closure_minimal ?_ hc h
  rintro _ ⟨_,W,rfl⟩
  exact W.spin_symmetric w a x b c

end UniqueCFT.Report
end
