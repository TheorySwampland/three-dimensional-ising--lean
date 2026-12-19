module

public import StressTensor.IsingIII.RealTime.Chain.Magnetic
import StressTensor.Shear.Fusion.Action
import StressTensor.Magnetic
import Mathlib.Tactic.Linarith

/-! The magnetic reading on a radius-r cube is the transported reading on
the unit cube times r to the power −Δ. The resulting uniform bound costs
at most one inverse gap at the small times used for spectral inversion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open UniqueCFT.Coupling (shiftLp shift_preserving)
open UniqueCFT.Radial (move move_ae move_zero move_add sample_preserving shift_ae)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {ρ : ℝ}

theorem magnetic_scale (hρ : 0 < ρ) :
    move (Probe.scale h p) (-Real.log ρ) (Probe.representative h p 0 1) =
      ρ^Δ • Probe.representative h p 0 ρ := by
  obtain ⟨f, hf⟩ := Shear.Fusion.exists_pinches 0
  have hg := Shear.Fusion.pinch_transport hf 0 hρ
  rw [smul_zero, zero_add] at hg
  have hs := Probe.scale h p
  have hp := Probe.representative_family h p
  obtain ⟨U, hu, hU⟩ := hf.forecast h (Probe.full h p) hs hp one_pos
  obtain ⟨V, hv, hV⟩ := hg.forecast h (Probe.full h p) hs hp hρ
  refine tendsto_nhds_unique_of_eventuallyEq
    (((move hs (-Real.log ρ)).continuous.tendsto _).comp hu) (hv.const_smul (ρ^Δ)) ?_
  filter_upwards [hU, hV] with n h₁ h₂
  obtain ⟨_, F, hF, hfu⟩ := h₁
  obtain ⟨_, G, hG, hgv⟩ := h₂
  have he : move hs (-Real.log ρ) F = ρ^Δ • G := by
    apply Lp.ext
    refine ((move_ae hs _ _).trans
      ((sample_preserving hs _).quasiMeasurePreserving.ae_eq_comp hF)).trans ?_
    filter_upwards [hG, Lp.coeFn_smul (ρ^Δ) G] with ω hw hz
    have hh := Shear.Fusion.sample_transport Δ 0 hρ ω (f n)
    rw [Coupling.shift_zero] at hh
    simp only [Function.comp_apply, hz, Pi.smul_apply, smul_eq_mul, hw, hh, mul_left_comm]
  have hext (r : ℝ) : Joint.exterior (0 : Point 2) r = {x | r < ‖x‖} := by
    ext x
    simp only [Joint.exterior, Set.mem_ofPred_eq, dist_zero_right]
  rw [Function.comp_apply, hfu, hgv, hext, hext,
    ← map_smul, ← he, KernelScale.projection_eq hs KernelScale.scales_exterior hρ,
    ← move_add, add_neg_cancel, move_zero]

/-- One numerical cap suffices for all centers and all radii. -/
def magneticCost : ℝ := 1 + |(magnetic_cap h p 0 one_pos).choose|

theorem magneticCost_pos : 0 < magneticCost h p := by
  unfold magneticCost
  positivity

include ha in
theorem magnetic_shell_bound (q : Point 2) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂(Probe.law μ p).toMeasure,
      |Probe.representative h p q ρ ω| ≤ magneticCost h p * (ρ^Δ)⁻¹ := by
  have hs := Probe.scale h p
  have hη := tangent h p ha
  have hr := Real.rpow_pos_of_pos hρ Δ
  have hb := (magnetic_cap h p 0 one_pos).choose_spec
  have he := magnetic_scale h p hρ
  have ht : ∀ᵐ ω ∂(Probe.law μ p).toMeasure,
      |Probe.representative h p 0 ρ ω| ≤ magneticCost h p * (ρ^Δ)⁻¹ := by
    have hv := move_ae hs (-Real.log ρ) (Probe.representative h p 0 1)
    rw [he] at hv
    filter_upwards [(sample_preserving hs (-Real.log ρ)).quasiMeasurePreserving.ae hb,
      hv, Lp.coeFn_smul (ρ^Δ) (Probe.representative h p 0 ρ)] with ω hω h₁ h₂
    rw [← div_eq_mul_inv, le_div_iff₀ hr, mul_comm, ← abs_of_pos hr, ← abs_mul,
      ← smul_eq_mul, ← Pi.smul_apply, ← h₂, h₁]
    exact hω.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  have hq := shift_ae hη q (Probe.representative h p 0 ρ)
  rw [magnetic_translate h p ha q 0 hρ, add_zero] at hq
  filter_upwards [(shift_preserving hη q).quasiMeasurePreserving.ae ht, hq] with ω hω hh
  rw [hh]
  exact hω

variable {p} (M : Unit.Model μ R p) (y : Place) {s t : ℝ}

theorem magnetic_bound (hs : 0 < s) (ht : 0 < t) :
    ‖magnetic h ha M y hs ht‖ ≤ magneticCost h p * ((min s t)^Δ)⁻¹ :=
  segment_norm M _ _ (mul_nonneg (magneticCost_pos h p).le
    (inv_pos.mpr (Real.rpow_pos_of_pos (lt_min hs ht) Δ)).le)
    (magnetic_shell_bound h p ha _ (lt_min hs ht)) _ _

theorem magnetic_small (hs : 0 < s) (hs' : s ≤ 1) :
    ‖magnetic h ha M y hs hs‖ ≤ magneticCost h p * s⁻¹ := by
  have hb := magnetic_bound h ha M y hs hs
  rw [min_self] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ hs ?_) (magneticCost_pos h p).le)
  · have hΔ := (StressTensor.dimension_bounds h.1.1 h.2.1.nonzero h.2.2.1).2
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs'
      (show Δ ≤ 1 by linarith)

end StressTensor.IsingIII.RealTime.Chain
end
