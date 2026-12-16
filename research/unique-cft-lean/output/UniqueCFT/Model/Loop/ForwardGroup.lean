module

public import UniqueCFT.Model.Loop.ForwardOpening
public import UniqueCFT.Model.Loop.ContactReverse
public import UniqueCFT.Lattice.Curve.RegionInner

/-! Both terminal groups and all their nonempty prefixes have exact
four-corner duality on the reconstructed plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open Entropy.Sweep.Curve Entropy.Sweep.ArcLoop.Reverse
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {η ρ : ℝ} {U V : Set ℂ} (q : Twin η ρ U V)

theorem local_windows (η ρ : ℝ) (o : Bool) :
    Windows (port η ρ o) (halfPort η ρ o false) (halfPort η ρ o true) :=
  ArcLoop.Reverse.windows (angle η o) 1 0 ρ o false

theorem half_open_port (η ρ : ℝ) (o i : Bool) : IsOpen (halfPort η ρ o i) :=
  piece_open (angle η o) 1 0 ρ o false i

theorem inner_base (k : ℕ) : q.rail.gate.inner.base k = port η ρ (ray k) :=
  (port_open _ _ _).interior_eq

theorem inner_piece (i : Bool) (k : ℕ) :
    q.rail.gate.inner.piece i k = halfPort η ρ (ray k) i :=
  (half_open_port _ _ _ _).interior_eq

theorem group_windows (k : ℕ) :
    Windows (q.rail.gate.inner.base k) (q.rail.gate.inner.piece false k)
      (q.rail.gate.inner.piece true k) := by
  rw [q.inner_base,q.inner_piece,q.inner_piece]
  exact local_windows _ _ _

variable (h : FixedArmLimit hμ hR α t)

include h

theorem group_regular (k : ℕ) :
    RegularUnions (planeNet (completedGround hμ hR).net) (q.rail.gate.inner.base k)
      (q.rail.gate.inner.piece false k) (q.rail.gate.inner.piece true k) := by
  rw [q.inner_base,q.inner_piece,q.inner_piece]
  exact regular_unions h (angle η (ray k)) 1 0 (ray k) false q.pos

theorem group_exact (k : ℕ) :
    ExactUnions (planeNet (completedGround hμ hR).net) (q.rail.gate.inner.base k)
      (q.rail.gate.inner.piece false k) (q.rail.gate.inner.piece true k) :=
  GNS.regular_exact (q.group_regular h k)

theorem prefix_exact (hu : Narrow.CurveCover (frontier U)) (hv : Narrow.CurveCover (frontier V))
    {n : ℕ} (hn : n ≤ q.rail.gate.inner.count) (hp : 0 < n) :
    ExactUnions (planeNet (completedGround hμ hR).net) (collect q.rail.gate.inner.base n)
      (collect (q.rail.gate.inner.piece false) n)
      (collect (q.rail.gate.inner.piece true) n) :=
  GNS.regular_exact (q.valid.cuts.inner.collected_regular
    ((q.regions hu hv).boundary q.seam_cover) (GNS.completed_local hμ hR).isotone
    (fun k _ => q.group_windows k) (fun k _ => q.group_regular h k) hn hp)

theorem joint_exact (hu : Narrow.CurveCover (frontier U)) (hv : Narrow.CurveCover (frontier V)) :
    Exact (planeNet (completedGround hμ hR).net) q.rail.gate.inner.joint :=
  (q.prefix_exact h hu hv le_rfl (by change 0 < 2; decide)).base

end UniqueCFT.Geometry.Roll.Twin
end
