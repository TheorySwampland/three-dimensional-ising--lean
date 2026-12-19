module

public import StressTensor.IsingIII.RealTime.Chain.Trace.Pair
import Mathlib.Tactic.Linarith

/-! The magnetic shell and the canonical sharp-time operator agree after
spatial smearing. Both external vectors belong to the original magnetic
GNS space and can be arbitrary before the two heat factors. -/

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
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Profile Reading sectionAt section_mem
  continuous_join join_shift)
open UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology
open UniqueCFT.Entropy.Kosaki
open scoped ENNReal

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {ρ : ℝ}
    {F : Reading Coupling.globalGerm (Probe.law μ p).toMeasure}
    {X Y V : Bulk (Probe.law μ p)} {f : RealTest}

include ha in
theorem trace_product (Q : Plane.Trace F) (hf : HasCompactSupport (f : Point 2 → ℝ)) (u : ℝ)
    (hρ : 0 < ρ) (hx : X ∈ record (Probe.law μ p) (outside (2*ρ)))
    (hy : Y ∈ record (Probe.law μ p) (outside (2*ρ)))
    (hv : V =ᵐ[(Probe.law μ p).toMeasure] fun ω => (F.value f u ω : ℂ) * Y ω) :
    (Joint.probeScale μ p : ℂ) * ⟪X, V⟫_ℂ =
      ∫ y : Place, (f (join u y) : ℂ) *
        ⟪X, multiplier (magnetic_cap h p (join 0 y) hρ) Y⟫_ℂ := by
  let G (y : Place) := multiplier (magnetic_cap h p (join 0 y) hρ) Y
  have hj : Continuous (join 0) := continuous_join.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous G :=
    multiplier_continuous ((magnetic_shell_continuous h p ha hρ).comp hj)
      (fun y => magnetic_shell_bound h p ha (join 0 y) hρ) (fun y => magnetic_cap h p _ hρ) Y
  let W := ∫ y : Place, (f (join u y) : ℂ) • G y
  have hw (A : Bulk (Probe.law μ p)) :
      ⟪A, W⟫_ℂ = ∫ y : Place, (f (join u y) : ℂ) * ⟪A, G y⟫_ℂ := by
    unfold W
    rw [← integral_inner (slice_integrable hf u hg)]
    simp only [inner_smul_right]
  refine Eq.trans ?_ (hw X)
  rw [← inner_smul_right]
  refine test_record ?_ hx
  intro A hA hb
  obtain ⟨Z, hZ, hz⟩ := external_product hA hy hb
  rw [inner_smul_right, ← external_inner hz hv, trace_complex h p ha Q hf u hρ hZ, hw]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  exact congrArg ((f (join u y) : ℂ) * ·)
    (external_inner hz (multiplier_ae (magnetic_cap h p (join 0 y) hρ) Y))

variable {p} (M : Unit.Model μ R p) {s t : ℝ}

abbrev sharpReading (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) := (Wick.traceProfile (tangent h p ha)).reading

abbrev sharp (u : ℝ) (f : RealTest) :=
  (sharpReading h p ha).field (Wick.identification (tangent h p ha) M.reconstruction) f u

/-- Joint square-integrability at the receiving side is supplied by the
actual field trace estimate. The comparison pays exactly one magnetic unit. -/
theorem magnetic_spatial (hf : HasCompactSupport (f : Point 2 → ℝ)) (u : ℝ)
    (hs : 0 < s) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (ξ η : GNS.space R) :
    (Joint.probeScale μ p : ℂ) *
      ⟪(timeHeat M.S).T s (M.J ξ), sharp h ha M u f ((timeHeat M.S).T t (M.J η))⟫_ℂ =
      ∫ y : Place, (f (join u y) : ℂ) * ⟪ξ, magnetic h ha M y hs ht.1 η⟫_ℂ := by
  have hη := tangent h p ha
  let D := Wick.traceProfile hη
  let G := D.reading
  let J := Wick.identification hη M.reconstruction
  let X := M.receiveIso hη (-s) ξ
  let Y := M.receiveIso hη t η
  obtain ⟨L, hL, hl⟩ := within_of_compact hf
  obtain ⟨_, _, hb⟩ := (D.estimate M.reconstruction).bound L hL
  obtain ⟨V, hv, _⟩ := hb f hl u t ht (M.J η)
  have hv' : V =ᵐ[(Probe.law μ p).toMeasure] fun ω => (G.value f u ω : ℂ) * Y ω := by
    filter_upwards [hv] with ω hω
    exact hω.trans Complex.real_smul
  have hX : X ∈ record (Probe.law μ p) (below 0) :=
    receive_left M hη (neg_nonpos.mpr hs.le) ξ
  have hY : Y ∈ record (Probe.law μ p) (above 0) := receive_right M hη ht.1.le η
  have hV : V ∈ record (Probe.law μ p) (above 0) := by
    have hh := Wick.plane_below hη (mem_lpMeas_iff_aestronglyMeasurable.mpr (G.measurable f u))
    have hh' := mem_lpMeas_iff_aestronglyMeasurable.mp hh
    have hy' := mem_lpMeas_iff_aestronglyMeasurable.mp hY
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable hh').mul hy').congr hv'.symm)
  have hfirst : (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto X =
      J ((timeHeat M.S).T s (M.J ξ)) := by
    unfold X J
    rw [project_receive_neg M hη hs.le, M.identification_apply, M.heat hs.le]
  have hsecond : (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto V =
      J (sharp h ha M u f ((timeHeat M.S).T t (M.J η))) := by
    have he := Plane.projection_product (G.measurable f u) hv
    unfold J sharp
    rw [Plane.Reading.field_apply, Wick.project hη M.reconstruction ht.1.le]
    exact he.multiply_eq.symm
  have he : ⟪X, V⟫_ℂ = ⟪(timeHeat M.S).T s (M.J ξ),
      sharp h ha M u f ((timeHeat M.S).T t (M.J η))⟫_ℂ := by
    rw [separate_zero hη hX hV, hfirst, hsecond, LinearIsometryEquiv.inner_map_map]
  let ρ := min s t / 2
  have hρ : 0 < ρ := half_pos (lt_min hs ht.1)
  have hle : 2*ρ = min s t := by unfold ρ; ring
  have hx : X ∈ record (Probe.law μ p) (outside (2*ρ)) :=
    record_mono (Set.subset_union_left (t := above (2*ρ)))
      (receive_left M hη (neg_le_neg (hle.le.trans (min_le_left _ _))) ξ)
  have hy : Y ∈ record (Probe.law μ p) (outside (2*ρ)) :=
    record_mono (Set.subset_union_right (s := below (-(2*ρ))))
      (receive_right M hη (hle.le.trans (min_le_right _ _)) η)
  rw [← he, trace_product h p ha D.trace hf u hρ hx hy hv']
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [magnetic_eq h ha M y hs ht.1 hρ (half_lt_self (lt_min hs ht.1)).le, segment_inner]

end StressTensor.IsingIII.RealTime.Chain
end
