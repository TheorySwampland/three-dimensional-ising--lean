module

public import UniqueCFT.Model.Loop.ChannelUnion
public import UniqueCFT.Model.Loop.GuardExact
public import UniqueCFT.Model.Loop.Admit
public import UniqueCFT.Lattice.Collar.Channel
public import UniqueCFT.Lattice.Collar.Outer
import Mathlib.Tactic.Linarith

/-! A single countable exceptional set suffices to remove the central
channel from every outer window at the two radial contacts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve GNS.Spectrum Set Metric Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R)
    {s r t η u ρ δ a : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {U V : Set ℂ}

def Opened (M : Set ℂ → VonNeumannAlgebra H) (r t u a ρ : ℝ) : Prop :=
  Curve.Exact M (interior (hole r t u ρ)) ∧
    GNS.ChannelExact M (r-a/8) (hole r t u ρ)

theorem Sector.channel_jump (g : Sector t u) (ha : 0 < a) (hr : 2*a < r) :
    {ρ ∈ Ioo a (2*a) | ¬ Opened (planeNet (completedGround hμ hR).net) r t u a ρ}.Countable := by
  apply GNS.countable_channel hμ hR ha hr
  · intro ρ hρ
    exact sdiff_subset.trans (closedBall_subset_closedBall (by linarith only [hρ.1,ha]))
  · exact fun _ _ => hole_curve _ _ _ _
  exact fun _ hρ _ hσ hs => g.hole_nesting (ha.trans_le hρ.1) hs (hσ.2.trans_lt hr)

theorem Opened.inside (_hp : Opened M r t u a ρ) (ha : a < ρ) (hs : r-a/8 ≤ s)
    (ha' : 0 < a) : closure (interior (hole r t u ρ)) ⊆ ball (0:ℂ) s := by
  exact (closure_minimal (interior_subset.trans sdiff_subset) isClosed_closedBall).trans
    (closedBall_subset_ball (by linarith only [ha,hs,ha']))

theorem Opened.outer (hp : Opened M r t u a ρ) (g : Size s r t η u ρ δ)
    (ha : a < ρ) (ha' : 0 < a) (hw : Curve.Windows (ball 0 r) U V)
    (he : Curve.ExactUnions M (ball 0 r) U V) :
    Curve.ExactUnions M ((g.outer U V).gate.inner.openedBase (ball 0 r)) U V :=
  hp.2.unions hw (ball_subset_ball (by linarith only [ha']))
    (hp.inside ha (by linarith only [ha']) ha') he

theorem Opened.guard (hp : Opened M r t u a ρ) (g : Size s r t η u ρ δ)
    (ha : a < ρ) (ha' : 0 < a) (hs : r-a/8 ≤ s)
    (he : Curve.ExactUnions M (base s r t η)
      (Band.openWing s r t η false) (Band.openWing s r t η true)) :
    Curve.ExactUnions M (g.plan.gate.inner.openedBase (base s r t η))
      (Band.openWing s r t η false) (Band.openWing s r t η true) :=
  hp.2.unions g.windows ((ball_subset_ball hs).trans (ball_base _ _ _ _))
    ((hp.inside ha hs ha').trans (ball_base _ _ _ _)) he

end UniqueCFT.Geometry.Collar.Band
end
