module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Pair.Main
public import StressTensor.IsingIII.RadialSpin.Pseudo.Color.Main
public import StressTensor.IsingIII.RadialSpin.Pseudo.Contact.Main
public import StressTensor.Probe.Law
import StressTensor.Color.Probe
import StressTensor.Orbit.Products
import StressTensor.RadialAnalytic.Probe
import StressTensor.Separation.Main
import UniqueCFT.Limit.Equivalence

/-! The magnetic witness supplies a nonzero scalar mode and the annular
products on one realization. Pair separation at a primal-dual contact
then excludes two nonzero states in the full double-mirror character. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open UniqueCFT.Transfer
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ η : FieldLaw}
    {Δ : ℝ} {z : ℝ → NormalizationFactor} {A : WightmanFamily 2}

theorem strict (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (h : IsMagneticCFTLimit ν z η A Δ) :
    ∃ (b : ℕ → ℝ) (r : Realization ν p b μ),
      Projects hμ hcf r → Cone.Strict (Third hμ hcf) (sectionCone hμ hcf r) := by
  have hf : IsFullScalingLimit ν p μ := by
    rw [UniqueCFT.eq_of_full_scaling_limit (Probe.full h p) hμ]
    exact Probe.full h p
  obtain ⟨V, hV⟩ := Joint.magnetic_family h hf hcf.1
  have hm := Shear.Element.magnetic_probes (Lower.Magnetic.of_tangent hμ hcf) h hf hV
  have hu := hm.mode hμ hcf
  have hb : Color.Reads (Shear.Element.point hμ hcf.1
      (Shear.Element.unit V (Joint.probeScale η p)⁻¹)) := Color.reads_unit hμ hcf h hf hV
  obtain ⟨_, hK, _⟩ := hcf.2
  obtain ⟨_, _, ⟨r⟩⟩ := exists_realization hμ
  obtain ⟨seed⟩ := Orbit.seed_exists
  refine ⟨_, r, ?_⟩
  intro hp x hx y hy hd ho
  have hpair := pairs_of_vanish (Orbit.loading h r hK seed) (Orbit.products r hK seed)
    zero_le_one hx.1 hy (vanish hp zero_le_one hx hy hd ho) hu hb
  exact zero_of_matrix hx.1 hy hu hb (Separation.separated_matrix hμ hcf (Probe.dimension_pos h)
    hx.1.2 hy.2 hu (hm.reflect hμ hcf) (hm.unit_ne_zero hμ hcf)
    (Cone.region_open 1) (fun _ hz => hz.1) (Cone.region_nonempty one_pos) hpair)

end StressTensor.IsingIII.RadialSpin.Pseudo
