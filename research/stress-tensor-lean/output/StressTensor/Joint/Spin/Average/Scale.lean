module

public import StressTensor.Joint.Spin.Average.Estimate
public import StressTensor.Spin.Product.Scale
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit

/-! A window radius selected in physical coordinates, before choosing
the mesh or the sequence of microscopic centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint.Average

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (arm)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {ρ δ ζ ε : ℝ} {b : ℕ}

theorem choose_radius (b : ℕ) (C D : ℝ) (hρ : 0 < ρ) (hζ : 0 < ζ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ (b : ℝ) * δ < ρ ∧ C * (δ / ρ)^ζ * D < ε := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb := ht.const_mul (b : ℝ)
  rw [mul_zero] at hb
  have hc := (((ht.div_const ρ).rpow_const (p := ζ) (Or.inr hζ.le)).const_mul C).mul_const D
  rw [zero_div, Real.zero_rpow hζ.ne', mul_zero, zero_mul] at hc
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((ht.eventually_lt_const hρ).and ((hb.eventually_lt_const hρ).and
      (hc.eventually_lt_const hε)))).exists

theorem mesh_room (ha : IsVanishingMesh a) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hb : (b : ℝ) * δ < ρ) :
    ∀ᶠ j in atTop, 0 < ⌊δ / a j⌋₊ ∧ b * ⌊δ / a j⌋₊ ≤ ⌊ρ / a j⌋₊ := by
  have hr := UniqueCFT.tendsto_floor_distance ha hδ (v := fun _ => δ) tendsto_const_nhds
  have hR := UniqueCFT.tendsto_floor_distance ha hρ (v := fun _ => ρ) tendsto_const_nhds
  filter_upwards [hr.eventually_const_lt hδ, (hr.const_mul (b : ℝ)).eventually_lt hR hb]
    with j hj h
  constructor
  · exact_mod_cast pos_of_mul_pos_right hj (ha.1 j).le
  · change (b : ℝ) * (a j * (⌊δ / a j⌋₊ : ℝ)) < a j * (⌊ρ / a j⌋₊ : ℝ) at h
    rw [mul_left_comm] at h
    exact_mod_cast (lt_of_mul_lt_mul_left h (ha.1 j).le).le

/-- The residual mass error vanishes at fixed window radius.
The remaining bound can then be made arbitrarily small by choosing δ. -/
theorem error_limit (h : IsMagneticCFTLimit ν z μ W Δ) (ha : IsVanishingMesh a)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hζ : 0 < ζ)
    {f : RealTest} {x : Point 2} (hf : IsUnitBumpAt f x (δ / 2)) (K C : ℝ) :
    Tendsto (fun j => (|1 - mass (a j) f| * K +
        mass (a j) f * (C * ((⌊δ / a j⌋₊ : ℝ) / ⌊ρ / a j⌋₊)^ζ)) *
        ((z (a j) : ℝ) * arm ν ⌊ρ / a j⌋₊)) atTop
      (𝓝 (C * (δ / ρ)^ζ * Real.sqrt (ρ ^ (-2 * Δ)))) := by
  have hr := UniqueCFT.tendsto_floor_distance ha hδ (v := fun _ => δ) tendsto_const_nhds
  have hR := UniqueCFT.tendsto_floor_distance ha hρ (v := fun _ => ρ) tendsto_const_nhds
  have hratio : Tendsto (fun j => (⌊δ / a j⌋₊ : ℝ) / ⌊ρ / a j⌋₊) atTop (𝓝 (δ / ρ)) :=
    (hr.div hR hρ.ne').congr fun j => mul_div_mul_left _ _ (ha.1 j).ne'
  have hweight := (hratio.rpow_const (p := ζ) (Or.inr hζ.le)).const_mul C
  have hnorm := StressTensor.Spin.normalized_arm h.1.1 h.2.1.nonzero h.2.2.1 ha hρ
  have hm := mass_limit ha hf
  have ht := ((((hm.const_sub 1).abs).mul_const K).add (hm.mul hweight)).mul hnorm
  simpa only [sub_self, abs_zero, zero_mul, zero_add, one_mul] using ht

end StressTensor.Joint.Average
end
