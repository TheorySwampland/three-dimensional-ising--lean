module

public import UniqueCFT.Model.Loop.Guard
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Lattice.Collar.Fill

/-! Exactness on all four conditioning domains that can arise
when reading the two guard wings successively. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Metric Entropy Entropy.Sweep Entropy.Pulse
open Geometry.Collar.Band GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {s r τ η : ℝ} (h : FixedArmLimit hμ hR α t) (g : Valid s r τ η)

include h g

theorem guard_exact :
    Curve.Exact (planeNet (completedGround hμ hR).net) (base s r τ η) :=
  h.exact_inset g.base_open g.base_window.bounded
    ⟨0,ball_base _ _ _ _ (mem_ball_self g.inner)⟩ g.inset

theorem guard_side_exact (i : Bool) :
    Curve.Exact (planeNet (completedGround hμ hR).net)
      (base s r τ η ∪ Geometry.Collar.Band.openWing s r τ η i) :=
  GNS.exact_fill hμ hR (g.base_open.union (g.wing_open i)) (g.filled_open i)
    (Valid.filled_subset i) (h.exact_inset (g.filled_open i)
      (isBounded_ball.subset (g.filled_ball i))
      ⟨0,.inl (ball_base _ _ _ _ (mem_ball_self g.inner))⟩ (g.filled_inset i)) (g.filled_seam i)

theorem guard_both_exact :
    Curve.Exact (planeNet (completedGround hμ hR).net) (base s r τ η ∪
      Geometry.Collar.Band.openWing s r τ η false ∪ Geometry.Collar.Band.openWing s r τ η true) :=
  GNS.exact_fill hμ hR ((g.base_open.union (g.wing_open false)).union (g.wing_open true))
    isOpen_ball (union_subset (union_subset g.base_ball (fun _ hz => hz.1)) (fun _ hz => hz.1))
    (h.exact_inset isOpen_ball isBounded_ball (nonempty_ball.mpr g.pos)
      (Curve.Inset.disk g.pos)) g.both_seam

end UniqueCFT.FixedArmLimit
end
