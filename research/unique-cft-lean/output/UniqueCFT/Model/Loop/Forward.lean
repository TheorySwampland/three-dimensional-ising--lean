module

public import UniqueCFT.Model.Fractional
public import UniqueCFT.Model.Loop.Fixed
public import UniqueCFT.Entropy.Roll.Forward
public import UniqueCFT.Conformal.Roll.Shrink
public import UniqueCFT.Geometry.Roll.ExteriorCover
import Mathlib.Tactic.Linarith

/-! A fractional comparison at the actual fixed tangent. For the
shrinking limit, a single finite larger contact suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter Set Real Metric Geometry.Roll Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {d κ ψ x b k : ℝ} (h : FixedArmLimit hμ hR α t)

include h

theorem roll_front (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048)) (hb : b ≤ x/2) :
    Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (ball 0 1)
      (linear κ b) (g x '' rear d ψ) ≤
    Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (ball 0 1)
      (front d 0 b) (g (-x) '' rear d ψ) := by
  obtain ⟨_,hs⟩ := h.scale
  exact Curve.charge_le_front (GNS.reconstructed_fractional hμ hR hs)
    (GNS.vacuum_information R).unit (GNS.completed_local hμ hR) hd hp hκ hx hb

theorem roll_shrink (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioo 0 (1/8)) (hk : 0 ≤ k) (hb : 0 < b) (he : k+b ≤ x/2)
    (hf : Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (ball 0 1)
      (front d k b) (g (-x) '' rear d ψ) ≠ ⊤) :
    Tendsto (fun m => Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
      (ball 0 1) (front d k m) (g (-x) '' rear d ψ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨_,hs⟩ := h.scale
  have hl : |-x| < 1 := by rw [abs_neg,abs_of_pos hx.1]; linarith only [hx.2]
  have ho := g_open_window hl (open_rear d ψ)
    (fun _ hz => rear_den hd hx (subset_closure hz))
  have hv := (rear_image_compact hd hx ψ).isBounded.subset (image_mono subset_closure)
  refine Curve.shrinking (GNS.vacuum_information R) (GNS.completed_local hμ hR)
    (GNS.reconstructed_scale hμ hR hs) hb (front_mono d k) ?_ ho hv
    (rear_old_disk hd hx) (front_rear_disjoint hd hp hx hk he) hf
  intro r hr
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < (r-1)/2 by linarith only [hr])] with m hm
  exact (front_ball (by linarith only [hd.1]) (by linarith only [he,hb,hx.2])).trans
    (ball_subset_ball (by linarith only [hm.2]))

theorem roll_shrink_real (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioo 0 (1/8)) (hk : 0 ≤ k) (hb : 0 < b) (he : k+b ≤ x/2)
    (hf : Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (ball 0 1)
      (front d k b) (g (-x) '' rear d ψ) ≠ ⊤) :
    Tendsto (fun m => (Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
      (ball 0 1) (front d k m) (g (-x) '' rear d ψ)).toReal) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [ENNReal.toReal_zero,Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.roll_shrink hd hp hx hk hb he hf)

end UniqueCFT.FixedArmLimit
end
