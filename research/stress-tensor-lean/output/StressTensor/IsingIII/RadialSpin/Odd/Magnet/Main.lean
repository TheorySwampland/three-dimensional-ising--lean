module

public import StressTensor.IsingIII.RadialSpin.Odd.Basic
public import StressTensor.Shear.Matrix.Spin
public import StressTensor.Color.Reading
public import StressTensor.Probe.Main
import StressTensor.Color.Probe
import StressTensor.RadialAnalytic.Normalization

/-! The magnetic point on the prescribed variance sphere. The spin sign
passes to the sphere through the limits of linear magnetic probes. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Shear.Element
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ η : FieldLaw}
    {Δ : ℝ} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}

private theorem probe_odd (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : Lower.Magnetic μ Δ) (f : RealTest) :
    spinLp hμ (probe hm f) = -probe hm f := by
  apply Lp.ext
  refine ((spinLp_ae hμ _).trans
    ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (probe_ae hm f))).trans ?_
  filter_upwards [Lp.coeFn_neg (probe hm f), probe_ae hm f] with ω h₁ h₂
  rw [h₁, Pi.neg_apply, h₂]
  rfl

/-- Pinching a single magnetic leg preserves its odd spin character. -/
theorem unit_odd (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {hm : Lower.Magnetic μ Δ} {V : Point 2 → ℝ → Ambient μ} {τ : ℝ}
    (hp : MagneticProbes hm V τ) : spin hμ (unit V τ) = -unit V τ := by
  obtain ⟨f, hf⟩ := Shear.Fusion.exists_pinches 0
  apply ext_inner_right ℝ
  intro v
  rw [← (spin hμ).inner_map_map (spin hμ _) v, spin_twice, inner_neg_left]
  refine tendsto_nhds_unique ((hp.unit_limit hμ hcf hf
    (below_outside μ (spin hμ v).property)).congr fun n => ?_)
    (hp.unit_limit hμ hcf hf (below_outside μ v.property)).neg
  rw [spin_val, ← (spinLp hμ).inner_map_map _ (spinLp hμ v.val), spinLp_twice,
    probe_odd, inner_neg_left]

variable (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

/-- The physical magnetic representative converted to the variance unit. -/
def magnet : Space (Probe.law η p) :=
  unit (Probe.representative h p) (Joint.probeScale η p)⁻¹

theorem magnet_probes :
    MagneticProbes (Probe.magnetic h p) (Probe.representative h p) (Joint.probeScale η p)⁻¹ :=
  magnetic_probes (Probe.magnetic h p) h (Probe.full h p) (Probe.representative_family h p)

include ha

/-- All four facts refer to the same sphere vector and the same mesh. -/
theorem magnet_facts :
    spin ((Probe.full h p).isSubsequentialScalingLimit ha) (magnet h p) = -magnet h p ∧
    (∀ v, reflect ((Probe.full h p).isSubsequentialScalingLimit ha) v (magnet h p) = magnet h p) ∧
    Mode (Probe.scale h p) Δ (magnet h p) ∧
    Color.Reads (point ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
      (magnet h p)) := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  have hcf := Probe.conformal h p
  have hp := magnet_probes h p
  exact ⟨unit_odd hμ hcf hp, hp.reflect hμ hcf, hp.mode hμ hcf,
    Color.reads_unit hμ hcf h (Probe.full h p) (Probe.representative_family h p)⟩

theorem magnet_ne_zero : magnet h p ≠ 0 :=
  (magnet_probes h p).unit_ne_zero ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p)

theorem magnet_norm_sq : ‖magnet h p‖^2 = (Joint.probeScale η p)⁻¹ ^ 2 := by
  obtain ⟨_, hK, _, hk⟩ := Probe.kernel h p
  exact (magnet_probes h p).unit_norm_sq ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p) hK hk

/-- Against exterior tests the magnetic insertion has the same conversion
factor at every center and every positive radius. -/
theorem magnet_pair {x : Point 2} {r : ℝ} {G : Ambient (Probe.law η p)}
    (hr : 0 < r) (hG : G ∈ localSpace (Probe.law η p) (outsideAt x r)) :
    ⟪insertAt ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) Δ
      (magnet h p) x r, G⟫ = ⟪(Joint.probeScale η p)⁻¹ • Probe.representative h p x (r/4), G⟫ :=
  (magnet_probes h p).point_pair ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p) hr hG

end StressTensor.IsingIII.RadialSpin.Odd
end
