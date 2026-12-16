module

public import UniqueCFT.Model.Loop.ContactSmoothOpening
public import UniqueCFT.Model.Loop.ContactReverse
public import UniqueCFT.Model.Loop.GateOpening
public import UniqueCFT.Lattice.Loop.ContactSmoothState

/-! All unmeasured windows in the second line cut have duality
throughout the interval of trial radii, before the classical
protection is selected. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop.Reverse.Size

open Set Metric Curve LineCut Narrow Tight GNS.Spectrum Pulse
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {L ρ r u : ℝ} (s : Size L ρ r) (h : FixedArmLimit hμ hR α t)

theorem trial_wing (m : ℝ) (o : Bool) (hu : Range ρ u) (i : Bool) :
    (s.trial m o u hu).gate.inner.wing i = ((s.radius_size hu).smoothGate m o).inner.wing i :=
  congrArg interior (flex_wing (s.bend m o hu) i)

theorem trial_base (m : ℝ) (o : Bool) (hu : Range ρ u) (k : ℕ) :
    (s.trial m o u hu).gate.inner.base k = base m L ρ u o (tag k) :=
  (base_open _ _ _ _ _ _).interior_eq

theorem trial_piece (m : ℝ) (o : Bool) (hu : Range ρ u) (i : Bool) (k : ℕ) :
    (s.trial m o u hu).gate.inner.piece i k = piece m L ρ u o (tag k) i :=
  (piece_open _ _ _ _ _ _ _).interior_eq

theorem trial_windows (m : ℝ) (o : Bool) (hu : Range ρ u) (k : ℕ) :
    Windows ((s.trial m o u hu).gate.inner.base k)
      ((s.trial m o u hu).gate.inner.piece false k)
      ((s.trial m o u hu).gate.inner.piece true k) := by
  rw [s.trial_base,s.trial_piece,s.trial_piece]
  exact windows _ _ _ _ _ _

include h

theorem trial_regular (m : ℝ) (o : Bool) (hu : Range ρ u) (k : ℕ) :
    RegularUnions (planeNet (completedGround hμ hR).net)
      ((s.trial m o u hu).gate.inner.base k)
      ((s.trial m o u hu).gate.inner.piece false k)
      ((s.trial m o u hu).gate.inner.piece true k) := by
  rw [s.trial_base,s.trial_piece,s.trial_piece]
  exact regular_unions h _ _ _ _ _ (s.radius_size hu).rad

theorem trial_opening (m : ℝ) (o : Bool) (hu : Range ρ u) :
    GateOpening (planeNet (completedGround hμ hR).net) (s.trial m o u hu) := by
  have hv := (s.radius_size hu).smooth_flex (s.bend m o hu)
  have hr := (s.radius_size hu).smooth_flex_regions (s.bend m o hu)
  obtain ⟨hg,he⟩ := GNS.gate_exact (hμ := hμ) (hR := hR) hv.cuts.inner
    (hr.boundary (rim_cover m L ρ u o))
    (fun k _ => s.trial_windows m o hu k) (fun k _ => s.trial_regular h m o hu k)
  have hx := (s.radius_size hu).smooth_opening h m o
  refine ⟨hg,he,fun i => ?_,?_,?_,hx.hole,hx.opened,hx.full⟩
  · rw [s.trial_wing]
    exact hx.wing i
  · rw [s.trial_wing]
    exact hx.left
  rw [s.trial_wing]
  exact hx.right

theorem family_opening (m : ℝ) (o : Bool) (hu : Range ρ u) :
    GateOpening (planeNet (completedGround hμ hR).net) (s.family m o u) := by
  rw [s.family_eq m o hu]
  exact s.trial_opening h m o hu

end UniqueCFT.Entropy.Sweep.ArcLoop.Reverse.Size
end
