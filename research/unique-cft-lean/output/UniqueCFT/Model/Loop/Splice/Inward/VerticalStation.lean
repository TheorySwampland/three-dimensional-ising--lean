module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalLine
public import UniqueCFT.Model.Loop.OuterPort
public import UniqueCFT.Model.Loop.GateOpening
public import UniqueCFT.Model.Loop.ContactEdge

/-! The two vertical stations are rigid images of regular disk-arm
windows. A raw observation and its interior differ only at the old
frontier, which also suffices for the two wing conditions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Set Metric Curve Narrow Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {m : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν m a μ}
    {hR : IsWightmanReconstruction μ R}
    {p : Track} {B U V : Set ℂ} {q : ℝ} (h : Vertical p B U V)

theorem station_windows (p : Track) (hq : 0 < q) (j : Bool) :
    Windows (pad p q j) (arm p q false j) (arm p q true j) := by
  have hl : 0 ≤ 3*q := mul_nonneg (by norm_num) hq.le
  have hw := (Windows.arm q hl hl).frame (-1) (-(center p q j))
  change Windows (go p q j ⁻¹' ball 0 q) _ _ at hw
  rw [go_disk] at hw
  exact hw

theorem station_regular (p : Track) (hf : FixedArmLimit hμ hR α t) (hq : 0 < q) (j : Bool) :
    RegularUnions (planeNet (completedGround hμ hR).net)
      (pad p q j) (arm p q false j) (arm p q true j) := by
  have hl : 0 ≤ 3*q := mul_nonneg (by norm_num) hq.le
  have hw := hf.outer_arms hq hl hl (-1) (-(center p q j))
  change RegularUnions _ (go p q j ⁻¹' ball 0 q) _ _ at hw
  rw [go_disk] at hw
  exact hw

theorem line_base (hq : 0 < q) (k : ℕ) :
    (h.line q hq).gate.inner.base k = pad p q (ArcLoop.Reverse.tag k) :=
  (station_windows p hq _).base.interior_eq

theorem line_piece (hq : 0 < q) (i : Bool) (k : ℕ) :
    (h.line q hq).gate.inner.piece i k = arm p q i (ArcLoop.Reverse.tag k) := by
  cases i
  · exact (station_windows p hq _).left.interior_eq
  exact (station_windows p hq _).right.interior_eq

theorem station_opening (hf : FixedArmLimit hμ hR α t) (hq : 0 < q)
    (hv : (h.line q hq).Valid) (hr : (h.line q hq).gate.Regions)
    (hs : CurveCover (rim p q))
    (he : Gate.OpeningDual (planeNet (completedGround hμ hR).net) (h.line q hq).gate.inner
      (interior (closure (U ∪ B ∪ V))ᶜ) (interior U) (interior V)) :
    LineCut.GateOpening (planeNet (completedGround hμ hR).net) (h.line q hq) := by
  obtain ⟨hg,hg'⟩ := GNS.gate_exact (hμ := hμ) (hR := hR) hv.cuts.inner (hr.boundary hs)
    (fun k _ => by rw [h.line_base,h.line_piece,h.line_piece]; exact station_windows p hq _)
    (fun k _ => by rw [h.line_base,h.line_piece,h.line_piece]; exact station_regular p hf hq _)
  exact ⟨hg,hg',he⟩

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
