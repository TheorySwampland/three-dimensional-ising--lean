module

public import UniqueCFT.Lattice.Roll.ForwardRadius
public import UniqueCFT.Model.Loop.Forward
public import UniqueCFT.Model.Loop.BridgeFee
public import UniqueCFT.Model.Loop.Arm
public import UniqueCFT.Model.Loop.Contract
import Mathlib.Tactic.Linarith

/-! The two local straight terminal contacts make the full active
charges finite on the reconstructed net. In particular no extra
finite-cost hypothesis is needed for the shrinking limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter Set Metric Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Geometry.Roll
open Entropy.Sweep.Inner.Saturation
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {d κ ψ x b k η ρ : ℝ} {U V : Set ℂ} (h : FixedArmLimit hμ hR α t)

include h

theorem twin_fee (hc : Twin η ρ U V) (hu : IsOpen U) (hv : IsOpen V)
    (ha : AtRadius ν t (GNS.unitContact hμ hR) ρ) :
    Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
      (ball 0 1) U V ≠ ⊤ :=
  h.bridge_fee (hc.windows hu hv)
    (h.exact_inset isOpen_ball isBounded_ball (nonempty_ball.mpr one_pos)
      (Curve.Inset.disk one_pos)) (hc.bridge ha)

theorem linear_fee (hα : 0 < α) (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048)) (hb : b ≤ x/2) :
    Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (ball 0 1)
      (linear κ b) (g x '' rear d ψ) ≠ ⊤ := by
  obtain ⟨φ,hφ,hg⟩ := h.extract hα
  obtain ⟨ρ,hρ,hr,ha⟩ := twin_radius hg hκ.1
  have hx' : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  exact (h.subsequence hφ).twin_fee (linear_twin hd hp hκ hx hb hρ hr)
    (open_linear _ _) (image_rear_open hd hx' ψ) ha

theorem front_fee (hα : 0 < α) (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) (he : k+b ≤ x/2) :
    Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (ball 0 1)
      (front d k b) (g (-x) '' rear d ψ) ≠ ⊤ := by
  obtain ⟨φ,hφ,hg⟩ := h.extract hα
  obtain ⟨ρ,hρ,hr,ha⟩ := twin_radius hg hx.1
  have hx' : |-x| ≤ 1/32 := by rw [abs_neg,abs_of_pos hx.1]; exact hx.2
  exact (h.subsequence hφ).twin_fee (front_twin hd hp hx hk he hρ hr)
    (open_front _ _ _) (image_rear_open hd hx' ψ) ha

theorem roll_shrink_finite (hα : 0 < α) (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioc 0 (1/32)) (hk : 0 ≤ k) (hb : 0 < b) (he : k+b ≤ x/2) :
    Tendsto (fun m => (Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
      (ball 0 1) (front d k m) (g (-x) '' rear d ψ)).toReal) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  h.roll_shrink_real hd hp ⟨hx.1,by linarith only [hx.2]⟩ hk hb he
    (h.front_fee hα hd hp hx hk he)

theorem roll_front_real (hα : 0 < α) (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048)) (hb : b ≤ x/2) :
    (Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (ball 0 1)
      (linear κ b) (g x '' rear d ψ)).toReal ≤
    (Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (ball 0 1)
      (front d 0 b) (g (-x) '' rear d ψ)).toReal :=
  ENNReal.toReal_mono (h.front_fee hα hd hp ⟨hx.1,by linarith only [hx.2,hκ.2]⟩
    le_rfl (by rwa [zero_add])) (h.roll_front hd hp hκ hx hb)

end UniqueCFT.FixedArmLimit
end
