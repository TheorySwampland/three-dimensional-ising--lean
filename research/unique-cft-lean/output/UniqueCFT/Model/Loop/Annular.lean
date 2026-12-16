module

public import UniqueCFT.Model.Loop.Channel
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith

/-! A flexible inner radius suffices for an annular comparison with
any prescribed exterior radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep Spectrum Set Metric Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R) {n Δ : ℝ}

theorem exact_annulus (hs : IsScaleCovariant μ Δ) (hn : 0 < n) :
    ∃ d ∈ Ioo (n/4) (n/2), Curve.Exact (planeNet (completedGround hμ hR).net)
      (ball (0:ℂ) n \ closedBall 0 d) := by
  let a := n/8
  let X (ρ : ℝ) := ball (0:ℂ) (n/2-ρ)
  have ha : 0 < a := by unfold a; linarith only [hn]
  have hr : 2*a < n := by unfold a; linarith only [hn]
  have hx (ρ) (hρ : ρ ∈ Icc a (2*a)) : X ρ ⊆ closedBall (0:ℂ) (n-a/2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [hρ.1,hr,ha]))
  have hc (ρ) (_ : ρ ∈ Icc a (2*a)) : CurveCover (frontier (X ρ)) :=
    (CurveCover.sphere _ _).mono frontier_ball_subset_sphere
  have hm (ρ) (_ : ρ ∈ Icc a (2*a)) (σ) (_ : σ ∈ Icc a (2*a)) (h : ρ < σ) :
      closure (X σ) ⊆ interior (X ρ) := by
    rw [(show IsOpen (X ρ) from isOpen_ball).interior_eq]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith only [h]))
  have he := countable_channel hμ hR ha hr hx hc hm
  have hd := exact_inset hμ hR hs isOpen_ball isBounded_ball
    (nonempty_ball.mpr hn) (Curve.Inset.disk (c := (0:ℂ)) hn)
  by_contra h
  apply (show a < 2*a by linarith only [ha]).not_ge
  apply Cardinal.Real.Ioo_countable_iff.mp
  apply he.mono
  intro ρ hρ
  refine ⟨hρ,fun hh => h ?_⟩
  have hy : n/2-ρ ∈ Ioo (n/4) (n/2) := by
    unfold a at hρ
    exact ⟨by linarith only [hρ.2],by linarith only [hρ.1,hn]⟩
  have hi := hh.2 (ball 0 n) isOpen_ball isBounded_ball
    (ball_subset_ball (by linarith only [ha])) hd
  refine ⟨n/2-ρ,hy,?_⟩
  unfold X at hi
  rwa [isOpen_ball.interior_eq,closure_ball (0:ℂ) (by linarith only [hy.1,hn] : n/2-ρ ≠ 0)] at hi

end UniqueCFT.GNS
end
