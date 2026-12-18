module

public import StressTensor.Lower.Principal
public import StressTensor.Lower.Radial.Main
public import StressTensor.Shear.Detect.Native
public import StressTensor.Native.Reading

/-! A nonzero third-level direction and equality in the sharp transfer
bound from the separated translation experiment. All stress inputs here
refer to the response of the original unit window. No calibrated lattice
stress, mixed correlation kernel or three-point coefficient enters. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open Shear (Direction LocalSector predict profile)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ η : FieldLaw}
    {Δ r R : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) (Q : Native.Shape hμ)
    {S : Ward.Reading} {z : ℝ → NormalizationFactor} {W : WightmanFamily 2}

/-- The off-diagonal component of the same unit window is detected by
a translated exterior pair. -/
theorem direction_of_reads (P : Native.Response hμ hcf.1)
    (V : Point 2 → ℝ → Ambient μ) (hr : Reads (P.data V).stress) :
    Direction hμ hcf.1 (P.W Native.face) := by
  obtain ⟨f,g,_,hn⟩ := Shear.Detect.native_pair hcf P V (Magnetic.of_tangent hμ hcf) hr
  apply P.direction hcf
  intro h
  exact hn (by rw [h,Submodule.coe_zero,inner_zero_left])

/-- The exponent and the upper constant are attained by a unit vector on
each inner sphere. This statement is independent of simplicity. -/
theorem sharp_transfer {u : Space μ} (hu : Direction hμ hcf.1 u)
    (hr : 0 < r) (hb : r ≤ R) :
    (∀ G ∈ localSpace μ (inside r), LocalSector hμ G → ‖predict R G‖ ≤ (r/R)^3 * ‖G‖) ∧
    ∃ F ∈ localSpace μ (inside r), LocalSector hμ F ∧ ‖F‖ = 1 ∧ ‖predict R F‖ = (r/R)^3 := by
  obtain ⟨v,hv,hn⟩ := hu.unit
  have hm := Shear.mode_smul hv.mode (r^3)
  have hw := Native.profile_reading hcf (hv.sector.smul (r^3)) hm
  refine ⟨fun _ hG hξ => Shear.outside_bound hμ hcf hr hb hG hξ,
    profile hcf.1 (r^3 • v) r, hw.supported _ hr,hw.character _ hr,?_,?_⟩
  · rw [Shear.profile_norm _ _ hr,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr _),
      hn,mul_one,inv_mul_cancel₀ (pow_ne_zero 3 hr.ne')]
  rw [Shear.predict_profile hμ hcf hm hr hb,Shear.profile_norm _ _ (hr.trans_le hb),
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr _),hn,mul_one,div_pow,div_eq_inv_mul]

/-- A fixed nonzero norm for the cubic exterior profiles at every
positive radius, with exact consistency between radii. -/
theorem shell_identity {u : Space μ} (hu : Direction hμ hcf.1 u) :
    0 < ‖u‖ ∧ (∀ r : ℝ, 0 < r → ‖cubic (profile hcf.1 u) r‖ = ‖u‖) ∧
      ∀ r R : ℝ, 0 < r → r ≤ R →
        (R/r)^3 • predict R (cubic (profile hcf.1 u) r) = cubic (profile hcf.1 u) R := by
  have hw := Native.profile_reading hcf hu.sector hu.mode
  refine ⟨norm_pos_iff.mpr hu.nonzero,fun r hr => ?_,
    fun _ _ hr hb => cubic_compatibility hw hr hb⟩
  rw [cubic_norm _ hr,Shear.predict_profile hμ hcf hu.mode hr le_rfl,
    Shear.profile_norm _ _ hr,mul_inv_cancel_left₀ (pow_ne_zero 3 hr.ne')]

/-- The only Ward input required here is the local test for two disjoint
positive probes and a divergence-free displacement translating one probe. -/
theorem direction (hw : IsMagneticCFTLimit ν z η W Δ)
    (hu : Radial.UnitPair (Magnetic.of_tangent hμ hcf) Q S (Joint.probeScale η p))
    (hs : Radial.PairSimilarity Δ S) (ho : Radial.Regular S) (ht : Radial.SeparatedWard η S) :
    Direction hμ hcf.1 ((Q.point hcf).W Native.face) :=
  direction_of_reads hcf (Q.point hcf) 0 (Radial.reads_of_witness hcf Q 0 hw hu hs ho ht)

end StressTensor.Lower
end
