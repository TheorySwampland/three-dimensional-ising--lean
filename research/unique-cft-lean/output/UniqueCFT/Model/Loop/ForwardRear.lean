module

public import UniqueCFT.Model.Loop.ForwardSkew
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Geometry.Roll.ExteriorInset
public import UniqueCFT.Lattice.Narrow.Separator
import Mathlib.Tactic.Linarith

/-! The whole rear sweep may fail to admit a common center of radial
contraction. A short backward disk automorphism followed by an even
smaller dilation pushes its closure into the open filled sweep. Both
operators can be removed in the strong topology in the stated order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Pulse Geometry.Wedge Geometry.Pulse Geometry.Roll
open GNS.Spectrum Set Filter Metric Real
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {w t : ℕ → ℝ}
    {R : WightmanFamily 2} {Δ α d ψ x : ℝ} {A : Set ℂ}
    {hμ : IsSubsequentialScalingLimit ν p w μ} {hR : IsWightmanReconstruction μ R}

namespace GNS

theorem exact_skew (hμ : IsSubsequentialScalingLimit ν p w μ)
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (ho : IsOpen A) (hn : A.Nonempty) (hb : A ⊆ closedBall 0 16)
    (hi : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[<] (1:ℝ), ∀ z ∈ closure A, s • g (-y) z ∈ A) :
    Curve.Exact (planeNet (completedGround hμ hR).net) A := by
  obtain ⟨U,hU⟩ := frame_unitary hμ hR hs
  apply (skewMotion_limit hR hs U).closed
  filter_upwards [hi,Ioo_mem_nhdsGT (show (0:ℝ) < 1/65536 by norm_num)] with y hi' hy
  apply (strength_scale hR hs (r := fun s : ℝ => s)
    (l := 𝓝[<] 1) nhdsWithin_le_nhds).closed
  filter_upwards [hi',Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with s hi'' hs'
  let T := ball (0:ℂ) 20 ∩ interior ((fun z => s • g (-y) z) ⁻¹' A)
  have ht : T ⊆ closedBall 0 20 := inter_subset_left.trans ball_subset_closedBall
  have hx : IsOpen T := isOpen_ball.inter isOpen_interior
  have hd : ∀ z ∈ closedBall (0:ℂ) 20, 1+(-y:ℝ)*z ≠ (0:ℂ) :=
    fun _ hz => by simpa [sub_eq_add_neg] using skew_den hy hz
  have hm : closure A ⊆ T := by
    intro z hz
    have he : z ∈ ball (0:ℂ) 20 := closedBall_subset_ball (by norm_num : (16:ℝ) < 20)
      (closure_minimal hb isClosed_closedBall hz)
    have hc := (g_continuousAt (hd z (ball_subset_closedBall he))).const_smul s
    exact ⟨he,mem_interior_iff_mem_nhds.mpr (hc.preimage_mem_nhds (ho.mem_nhds (hi'' z hz)))⟩
  have he := completed_buffer hμ hR (isBounded_closedBall.subset hb) hx
    (hn.mono (subset_closure.trans hm)) hm
  have hg := g_open_window (x := -y)
    (by rw [abs_neg,abs_of_pos hy.1]; linarith only [hy.2]) hx (fun _ hz => hd _ (ht hz))
  refine (conjugate_mono _ (conjugate_mono _ he)).trans ?_
  rw [skewMotion_image hμ hR hs hU hy hx ht,strength_image hμ hR hs hs'.1 hg,image_image]
  exact (completed_local hμ hR).isotone (image_subset_iff.mpr
    (fun _ hz => interior_subset hz.2))

end GNS

theorem FixedArmLimit.exact_rear (h : FixedArmLimit hμ hR α t)
    (hd : d ∈ Icc (3/2) 3) (hp : ψ ∈ Ioo 0 π) (hx : |x| ≤ 1/32) :
    Curve.Exact (planeNet (completedGround hμ hR).net)
      (ball 0 1 ∪ g x '' rear d ψ) := by
  obtain ⟨_,hs⟩ := h.scale
  have hi := image_sweep_subset d hx hp.1.le
  have hn := (nonempty_ball.mpr (zero_lt_one : (0:ℝ)<1)).mono (subset_union_left.trans hi)
  have ho := image_sweep_open hd hx ψ
  have he := GNS.exact_skew hμ hR hs ho hn (image_sweep_bound hd hx ψ) (sweep_inset hd hp hx)
  exact GNS.exact_fill hμ hR (isOpen_ball.union (image_rear_open hd hx ψ)) ho hi he
    ((Narrow.CurveCover.sphere _ _).mono (image_sweep_seam hd hx ψ))

end UniqueCFT
end
