module

public import UniqueCFT.Model.Loop.ChannelUnion
public import UniqueCFT.Lattice.Loop.Splice.Region
import Mathlib.Tactic.Linarith

/-! The central hole shrinks strictly when the two tangent pads
grow. Its shrinking boundary stays inside the original disk. The
channel argument then handles all exterior wings at once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Pulse Entropy.Sweep GNS.Spectrum Set Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Entropy.Sweep.Splice

variable {r ρ σ : ℝ} {z : ℂ} {j : Bool}

private theorem along_sq (r ρ : ℝ) (j : Bool) (z : ℂ) :
    dist z (station r ρ j)^2 = cross j z ^ 2 + (along j z - (r-ρ))^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  cases j <;> simp [cross,along,station,add_comm,pow_two]

theorem pad_larger (hs : ρ < σ) (hz : ‖z‖ ≤ r-σ)
    (hp : z ∈ closedBall (station r ρ j) ρ) : z ∈ pad r σ j := by
  have ha : along j z ≤ ‖z‖ := by
    cases j
    · exact (le_abs_self _).trans (Complex.abs_im_le_norm z)
    exact (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have hi : dist z (station r σ j) ≤ dist z (station r ρ j) := by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg,along_sq,along_sq,
      sub_sq_comm (along j z),sub_sq_comm (along j z),add_le_add_iff_left]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (ha.trans hz))
      (by linarith only [hs]) 2
  exact mem_ball.mpr ((hi.trans (mem_closedBall.mp hp)).trans_lt hs)

theorem hole_strict (hs : ρ < σ) :
    closure (hole r σ) ⊆ interior (hole r ρ) := by
  let A := ball (0:ℂ) (r-ρ) \
    (closedBall (station r ρ false) ρ ∪ closedBall (station r ρ true) ρ)
  have ho : IsOpen A := isOpen_ball.sdiff (isClosed_closedBall.union isClosed_closedBall)
  have hi : A ⊆ hole r ρ := sdiff_subset_sdiff ball_subset_closedBall
    (union_subset_union ball_subset_closedBall ball_subset_closedBall)
  apply Subset.trans _ (interior_maximal hi ho)
  have hx : closure (hole r σ) ⊆ closedBall (0:ℂ) (r-σ) :=
    closure_minimal sdiff_subset isClosed_closedBall
  have hh : closure (hole r σ) ⊆ (pair r σ)ᶜ :=
    closure_minimal (fun _ hz => hz.2) (isOpen_ball.union isOpen_ball).isClosed_compl
  intro z hz
  have hn := mem_closedBall_zero_iff.mp (hx hz)
  refine ⟨(hx.trans (closedBall_subset_ball (by linarith only [hs]))) hz,?_⟩
  rintro (h|h)
  · exact hh hz (.inl (pad_larger hs hn h))
  exact hh hz (.inr (pad_larger hs hn h))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Prepared (M : Set ℂ → VonNeumannAlgebra H) (r c ρ : ℝ) : Prop :=
  Curve.Exact M (interior (hole r ρ)) ∧ GNS.ChannelExact M (r-c/8) (hole r ρ)

end Entropy.Sweep.Splice

namespace GNS

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {R : WightmanFamily 2} {r c : ℝ}

theorem countable_splice (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hc : 0 < c) (hl : 4*c < r) :
    {ρ ∈ Ioo c (2*c) | ¬ Splice.Prepared (planeNet (completedGround hμ hR).net) r c ρ}.Countable := by
  apply countable_channel hμ hR (X := Splice.hole r) hc (by linarith only [hc,hl])
  · intro ρ hρ
    exact sdiff_subset.trans (closedBall_subset_closedBall (by linarith only [hρ.1,hc]))
  · exact fun _ _ => Splice.hole_curve _ _
  exact fun _ _ _ _ hs => Splice.hole_strict hs

end GNS
end UniqueCFT
end
