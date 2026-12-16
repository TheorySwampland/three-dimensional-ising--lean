module

public import UniqueCFT.Model.Loop.Contract
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Entropy.Roll.ForwardInset
public import UniqueCFT.Lattice.Narrow.Separator
import Mathlib.Tactic.Linarith

/-! Exact duality of the actual small swept disk and its active wing.
The omitted internal circular seam is removed through the curve
cover theorem, after applying the contraction to the filled sweep. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Metric Geometry.Roll Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {d κ b k : ℝ} (h : FixedArmLimit hμ hR α t)

include h

theorem exact_driven {A : Set ℂ} (ho : IsOpen A) (hb : Bornology.IsBounded (A \ closedBall 0 1))
    (hc : ball 0 1 ⊆ A) (hi : Curve.Inset A 0) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (ball 0 1 ∪ (A \ closedBall 0 1)) := by
  have hu := (isBounded_closedBall.union hb).subset
    (show A ⊆ closedBall 0 1 ∪ A \ closedBall 0 1 by
      intro z hz
      by_cases he : z ∈ closedBall 0 1
      · exact Or.inl he
      exact Or.inr ⟨hz,he⟩)
  have hn := (nonempty_ball.mpr (zero_lt_one : (0:ℝ) < 1)).mono hc
  refine GNS.exact_fill hμ hR (isOpen_ball.union (ho.sdiff isClosed_closedBall)) ho
    (union_subset hc sdiff_subset) (h.exact_inset ho hu hn hi) ((Narrow.CurveCover.sphere 0 1).mono ?_)
  rintro z ⟨hz,hn⟩
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp (by
    by_contra he
    exact hn (Or.inr ⟨hz,he⟩))) (le_of_not_gt fun he => hn (Or.inl (mem_ball.mpr he))))

theorem exact_front (hd : 0 < d) (hk : k ∈ Icc 0 1) (hb : b ∈ Ico 0 1) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (ball 0 1 ∪ front d k b) := by
  refine h.exact_driven (A := frontSweep d k b) (drift_open _ _ _)
    (isBounded_ball.subset (front_ball hd hk.2)) ?_ (.front hd hk.1 hb.2)
  intro z hz
  exact ⟨0,⟨le_rfl,hb.1⟩,by simpa using mem_ball.mp hz⟩

theorem exact_linear (hκ : κ ∈ Icc 0 1) (hb : b ∈ Ico 0 (1/2)) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (ball 0 1 ∪ linear κ b) := by
  refine h.exact_driven (A := linearSweep κ b) (by rw [drift_linear]; exact drift_open _ _ _)
    (isBounded_ball.subset (linear_ball hκ.1)) ?_ (.linear hκ.2 hb.2)
  intro z hz
  exact ⟨0,⟨le_rfl,hb.1⟩,by simpa using mem_ball.mp hz⟩

end UniqueCFT.FixedArmLimit
end
