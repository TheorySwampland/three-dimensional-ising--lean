module

public import UniqueCFT.Model.Loop.Endpoint
public import UniqueCFT.Lattice.Loop.Roll
public import UniqueCFT.Lattice.Inner.Saturation.Radius

/-! Along a quiet approach to a saturated fixed law, all finite arms
and half arms are available on the original mesh. Their common law
also supplies the vanishing modulus for short contacts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Entropy.Sweep.Inner.Saturation Selection Selection.Loop Selection.FiniteArm GNS.Spectrum
open Entropy.Sweep.Inner
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {Δ α : ℝ} {k T L : ℕ → ℕ}
    {P : AngularProfile} {I : ℝ → ℝ → ℝ → ℝ} {Z : ℕ → MotionPoint → ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

abbrev GNS.unitContact (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) :=
  netContact (GNS.vacuum R) (planeNet (completedGround hμ hR).net) 1

/-- All entries refer to the same field law and to a fixed
reconstruction, including the full unmasked contacts. -/
structure FixedArmLimit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (α : ℝ) (t : ℕ → ℝ) : Prop where
  late : Tendsto t atTop atTop
  field : IsSubsequentialScalingLimit ν p (fun j => exp (-(t j))) μ
  scale : ∃ Δ, IsScaleCovariant μ Δ
  law : ArmLaw (GNS.unitContact hμ hR) (physicalStrip μ 1 / 2)
  slope : armSlope (GNS.unitContact hμ hR) = physicalStrip μ 1 / 2
  arms : Restored ν α t (GNS.unitContact hμ hR)
  masked : ∃ (w : ℕ → ℝ → ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    (∀ j, Mask (angleMask (w j)) (e j)) ∧
    Saturated (timeMeasure α) (fun j s => maskedArms ν (w j) (t j+s)) (GNS.unitContact hμ hR)

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem masked_subsequence {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (w : ℕ → ℝ → ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
      (∀ j, Mask (angleMask (w j)) (e j)) ∧
      Saturated (timeMeasure α) (fun j s => maskedArms ν (w j) ((t ∘ φ) j+s))
        (GNS.unitContact hμ hR) := by
  obtain ⟨w,e,he,hw,hs⟩ := h.masked
  exact ⟨w ∘ φ,e ∘ φ,he.comp hφ.tendsto_atTop,fun j => hw (φ j),
    hs.slope.comp hφ.tendsto_atTop,fun a ha => (hs.excess a ha).comp hφ.tendsto_atTop,
    fun a b ha hb => (hs.contact a b ha hb).comp hφ.tendsto_atTop⟩

theorem small {C : ℝ} (hC : 0 < C) :
    Tendsto (fun b => ConcaveArm.modulus (armLimit (GNS.unitContact hμ hR))
      (physicalStrip μ 1 / 2) (C*b)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have he := h.law.hasDerivWithinAt_limit
  rw [h.slope] at he
  have hs : Tendsto (fun b => C*b) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    exact ⟨by simpa only [id_eq, mul_zero] using ht.const_mul C,
      (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).mono
        fun _ hb => mul_pos hC hb⟩
  exact (ConcaveArm.modulus_tendsto he).comp hs

/-- Preserve the short length in the estimate, even when it is far
smaller than the other arm. -/
theorem thin {v w s : ℝ} (hv : v ∈ Icc 0 s) (hw : w ∈ Icc 0 s) :
    GNS.unitContact hμ hR v w ≤ v *
      ConcaveArm.modulus (armLimit (GNS.unitContact hμ hR)) (physicalStrip μ 1 / 2) s := by
  rw [← h.slope, h.law.defect hv.1 hw.1]
  exact (ConcaveArm.defect_bounds h.law.limit_concave h.law.limit_zero
    h.law.hasDerivWithinAt_limit hv.1 hw.1 hv.2 hw.2).2

theorem extract (hα : 0 < α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ r ∂volume.restrict (Ioi 0),
      AtRadius ν (t ∘ φ) (GNS.unitContact hμ hR) r :=
  h.arms.extract_radius hα h.law

end FixedArmLimit

theorem AngularInput.fixed_arms
    (h : AngularInput ν P I Z) (hr : Reserve P.p h.reserve P.η) (hp : P.p ≤ 1/12)
    (ha : AngularProbe.ArmBudget ν P h.reserve)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence P.table T L k t)
    (hm : Tendsto (magneticOrbit ν p ∘ t) atTop (𝓝 (lawProfile μ)))
    (hs : IsScaleCovariant μ Δ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (hz : NetSaturation (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (physicalStrip μ)) :
    FixedArmLimit hμ hR P.α t ∧ RetainedLimit ν P h.reserve t := by
  have hv := (GNS.vacuum_information R).unit
  obtain ⟨s,_,hl,_⟩ := (Selection.ae_exp_iff.mpr hz).exists
  have hl' := (GNS.reconstructed_scale hμ hR hs _ (exp_pos s)).armLaw_scale
    hv (exp_pos s) (r := 1) (g := physicalStrip μ (2 * exp s)) (by rwa [mul_one])
  rw [← GNS.reconstructed_strip hμ hR] at hz
  have he := GNS.reconstructed_slope hμ hR hs hz
  have hy := slope_unit_le hv ((GNS.completed_local hμ hR).straight
    hv (GNS.completed_rigid hμ hR) (GNS.completed_cover hμ hR 1))
  rw [he] at hy
  have hl'' := hl'.sharp
  rw [he] at hl''
  obtain ⟨_,_,hd,hK,hpoly⟩ := ha.polygon
  exact ⟨⟨ht.time,(isSubsequentialScalingLimit_iff_magneticOrbit ht.time).mpr hm,
    ⟨Δ,hs⟩,hl'',he,h.quiet_restored hr hk ht hm hs hμ hR hy hpoly hd hK,
    ⟨fun j => retainedWeight P.p h.reserve (P.scale (k j)),fun j => P.scale (k j),
      (P.small.mono_right nhdsWithin_le_nhds).comp hk,
      fun j => (hr.retained (P.admissible _)).valid,
      (h.quiet_saturation hr hk ht hm hs hμ hR hy).2⟩⟩,
    h.quiet_retained_of_lower hr hp hk ht hm hs hμ hR hy⟩

end UniqueCFT
end
