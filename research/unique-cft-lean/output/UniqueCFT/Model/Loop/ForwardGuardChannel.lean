module

public import UniqueCFT.Model.Loop.ForwardGuardBase
public import UniqueCFT.Lattice.Roll.ForwardGuardChannel
public import UniqueCFT.Model.Loop.ForwardUnion
import Mathlib.Tactic.Linarith

/-! The duality of the opened disk and the opened disk with one
external wing follows from the same channel, followed by removal
of the terminal circles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Twin

open Set Metric Narrow Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {R : WightmanFamily 2} {η ρ c : ℝ} {U V : Set ℂ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    (q : Twin η ρ U V)

include q

theorem channel_exact (hc : 0 < c) (hu : IsOpen U) (hv : IsOpen V)
    (hp : Prepared (planeNet (completedGround hμ hR).net) η c ρ)
    (he : Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 1) U V) :
    Curve.ExactUnions (planeNet (completedGround hμ hR).net) (openedDisk η ρ) U V := by
  have hi : closure (interior (hole η ρ)) ⊆ ball (0:ℂ) 1 :=
    (closure_minimal (interior_subset.trans (hole_bound (le_refl ρ)))
      isClosed_closedBall).trans (closedBall_subset_ball (by linarith only [q.pos]))
  exact hp.channel.unions (q.windows hu hv)
    (ball_subset_ball (by linarith only [hc] : 1-c/8 ≤ 1)) hi he

theorem both_exact (hu : IsOpen U) (hv : IsOpen V)
    (he : Curve.ExactUnions (planeNet (completedGround hμ hR).net) (openedDisk η ρ) U V)
    (i : Bool) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (both η ρ i) ∧
    Curve.Exact (planeNet (completedGround hμ hR).net) (both η ρ i ∪ outer U V i) := by
  have ho : IsOpen (outer U V i) := by cases i; exact hu; exact hv
  have ht : Curve.Exact (planeNet (completedGround hμ hR).net)
      (openedDisk η ρ ∪ outer U V i) := by
    cases i
    · exact he.left
    exact he.right
  refine ⟨GNS.exact_fill hμ hR (both_open _ _ _) (openedDisk_open _ _)
      (q.both_inside i) he.base (q.opening_seam i),
    GNS.exact_fill hμ hR ((both_open _ _ _).union ho) ((openedDisk_open _ _).union ho)
      (union_subset_union (q.both_inside i) Subset.rfl) ht ((q.opening_seam i).mono ?_)⟩
  rintro z ⟨hz,hn⟩
  exact ⟨hz.resolve_right fun hh => hn (Or.inr hh),fun hh => hn (Or.inl hh)⟩

end UniqueCFT.Geometry.Roll.Twin
end
