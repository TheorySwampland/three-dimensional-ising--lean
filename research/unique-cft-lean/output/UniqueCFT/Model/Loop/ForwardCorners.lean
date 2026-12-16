module

public import UniqueCFT.Model.Loop.ForwardUnion
public import UniqueCFT.Model.Loop.Admit
import Mathlib.Tactic.Linarith

/-! All four pure quantum corners at the two actual contact triples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Metric Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Geometry.Roll
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {d κ ψ x b k : ℝ} (h : FixedArmLimit hμ hR α t)

include h

theorem roll_corners (hα : 0 < α) (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioc 0 (2*π/3))
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) (hb : 0 ≤ b) (he : k+b ≤ x/2) :
    Curve.ExactUnions (planeNet (completedGround hμ hR).net)
      (ball 0 1) (front d k b) (g (-x) '' rear d ψ) := by
  have hx' : |-x| ≤ 1/32 := by rw [abs_neg,abs_of_pos hx.1]; exact hx.2
  exact ⟨h.exact_inset isOpen_ball isBounded_ball (nonempty_ball.mpr one_pos)
    (Curve.Inset.disk one_pos),
    h.exact_front (by linarith only [hd.1]) ⟨hk,by linarith only [he,hb,hx.2]⟩
      ⟨hb,by linarith only [he,hk,hx.2]⟩,
    h.exact_rear hd ⟨hp.1,by linarith only [hp.2,pi_pos]⟩ hx',h.exact_roll hα hd hp hx hk hb he⟩

theorem straight_corners (hα : 0 < α) (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioc 0 (2*π/3))
    (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048)) (hb : b ∈ Icc 0 (x/2)) :
    Curve.ExactUnions (planeNet (completedGround hμ hR).net)
      (ball 0 1) (linear κ b) (g x '' rear d ψ) := by
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  exact ⟨h.exact_inset isOpen_ball isBounded_ball (nonempty_ball.mpr one_pos)
    (Curve.Inset.disk one_pos),
    h.exact_linear ⟨hκ.1.le,hκ.2⟩ ⟨hb.1,by linarith only [hb.2,hx.2,hκ.2]⟩,
    h.exact_rear hd ⟨hp.1,by linarith only [hp.2,pi_pos]⟩ hx',h.exact_straight hα hd hp hκ hx hb⟩

end UniqueCFT.FixedArmLimit
end
