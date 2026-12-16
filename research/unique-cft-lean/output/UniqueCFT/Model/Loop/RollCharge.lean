module

public import UniqueCFT.Model.Loop.ForwardFee
public import UniqueCFT.Model.Loop.RollShift
public import UniqueCFT.Lattice.Roll.RollSample
public import UniqueCFT.Entropy.Pulse.Charge
import Mathlib.Tactic.Linarith

/-! The two moving physical charges on the fixed reconstructed plane.
Zero weight is retained in the sample space, and gives zero charge
even before the motion is contracted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Metric Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum
open Geometry.Roll Selection Selection.Loop PulseWord.Algebra
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω]
    {x k κ ℓ C : ℝ} {u : RollPoint}

def frontCharge (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (Q : AngularProbe P Ω) (x k ℓ : ℝ) (u : RollPoint) :=
  (Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
    (ball 0 1) (front (distanceRatio u) k (runLength Q ℓ u))
    (g (-x) '' rear (distanceRatio u) u.1.2)).toReal

def linearCharge (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (Q : AngularProbe P Ω) (x κ ℓ : ℝ) (u : RollPoint) :=
  (Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
    (ball 0 1) (linear κ (runLength Q ℓ u))
    (g x '' rear (distanceRatio u) u.1.2)).toReal

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {Q : AngularProbe P Ω}

theorem front_zero (hz : runLength Q ℓ u = 0) :
    frontCharge hμ hR Q x k ℓ u = 0 := by
  let M := planeNet (completedGround hμ hR).net
  have he : join (M (ball 0 1)) (M ∅) = M (ball 0 1) :=
    le_antisymm (join_le.mpr ⟨le_rfl,(GNS.completed_local hμ hR).isotone (empty_subset _)⟩)
      (le_join_left _ _)
  rw [frontCharge,hz,empty_front,Curve.charge,he,chargeAt_self,ENNReal.toReal_zero]

variable (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
include h hα

theorem sample_order (hQ : Q.Centered) (hB : ∀ z, Q.weight z ≤ C)
    (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048))
    (hh : 0 ≤ ℓ) (hb : 2*(ℓ*C) ≤ x/2) (hu : OnArc u) :
    linearCharge hμ hR Q x κ ℓ u ≤ frontCharge hμ hR Q x 0 ℓ u :=
  h.roll_front_real hα hu.ratio hu.phase.2 hκ hx ((hu.length hQ hB hh).2.trans hb)

theorem sample_shrink (hQ : Q.Centered) (hx : x ∈ Ioc 0 (1/32))
    (hk : 0 ≤ k) (hh : 0 ≤ ℓ) (hk' : k < x/2) (hu : OnArc u) :
    Tendsto (fun v => frontCharge hμ hR Q x k (v*ℓ) u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp : 0 ≤ runLength Q ℓ u :=
    div_nonneg (mul_nonneg hh (hQ.weight_nonneg _)) hu.pos.le
  rcases hp.eq_or_lt with he|he
  · have hz (v : ℝ) : frontCharge hμ hR Q x k (v*ℓ) u = 0 :=
      front_zero (by rw [runLength_mul,← he,mul_zero])
    simp_rw [hz]
    exact tendsto_const_nhds
  have hc := h.roll_shrink_finite hα hu.ratio hu.phase.2 hx hk (sub_pos.mpr hk')
    (by linarith)
  have hm : Tendsto (fun v => v*runLength Q ℓ u) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    exact ⟨by simpa only [id_eq,zero_mul] using ht.mul_const (runLength Q ℓ u),
      (show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin).mono fun _ hv => mul_pos hv he⟩
  simp_rw [frontCharge,runLength_mul]
  exact hc.comp hm

end UniqueCFT.FixedArmLimit
end
