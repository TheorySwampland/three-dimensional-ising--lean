module

public import StressTensor.IsingIII.RealTime.Chain.Scale
public import StressTensor.IsingIII.RealTime.Chain.Mixed
public import StressTensor.IsingIII.RealTime.Continuity
import Mathlib.Tactic.Linarith

/-! Reflection and consistency for a magnetic point. Every identity
uses the same projected magnetic reading as the Euclidean mixed word. -/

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
open UniqueCFT.Radial (reflectLp reflectLp_shift reflectLp_ae mirror mirror_axis)
open UniqueCFT.Coupling (shiftLp)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {ρ : ℝ}

theorem magnetic_reflect_zero (hρ : 0 < ρ) :
    reflectLp (tangent h p ha) (Radial.axis 0) (Probe.representative h p 0 ρ) =
      Probe.representative h p 0 ρ := by
  obtain ⟨f, hf⟩ := Shear.Fusion.exists_pinches 0
  let v := Radial.axis 0
  have hg := Shear.Fusion.pinch_reflect hf v
  rw [Radial.mirror_zero] at hg
  have hp := Probe.representative_family h p
  obtain ⟨U, hu, hU⟩ := hf.forecast h (Probe.full h p) (Probe.scale h p) hp hρ
  obtain ⟨V, hv, hV⟩ := hg.forecast h (Probe.full h p) (Probe.scale h p) hp hρ
  have hη := tangent h p ha
  refine tendsto_nhds_unique_of_eventuallyEq
    (((reflectLp hη v).continuous.tendsto _).comp hu) hv ?_
  filter_upwards [hU, hV] with n h₁ h₂
  obtain ⟨_, F, hF, hfu⟩ := h₁
  obtain ⟨_, G, hG, hgv⟩ := h₂
  have he : reflectLp hη v F = G := by
    apply Lp.ext
    exact ((reflectLp_ae hη v F).trans (((mirror v).preserving hη).quasiMeasurePreserving.ae_eq_comp
      hF)).trans hG.symm
  have hext : Joint.exterior (0 : Point 2) ρ = {x | ρ < ‖x‖} := by
    ext x
    simp only [Joint.exterior, Set.mem_ofPred_eq, dist_zero_right]
  rw [Function.comp_apply, hfu, hgv, hext, ← he]
  exact time_cube hη ρ F

theorem magnetic_reflect (y : Place) (hρ : 0 < ρ) :
    Wick.reflectLp (tangent h p ha) (Probe.representative h p (join 0 y) ρ) =
      Probe.representative h p (join 0 y) ρ := by
  have hq := magnetic_translate h p ha (join 0 y) 0 hρ
  rw [add_zero] at hq
  have he : (mirror (Radial.axis 0)).motion (join 0 y) = join 0 y := by
    funext i
    rw [mirror_axis]
    split
    · subst i
      rw [join_zero, neg_zero]
    · rfl
  rw [time_reflection, ← hq, reflectLp_shift, he, magnetic_reflect_zero h p ha hρ]

include ha in
theorem magnetic_shell_continuous (hρ : 0 < ρ) :
    Continuous fun q => Probe.representative h p q ρ := by
  have he (q : Point 2) : shiftLp (tangent h p ha) q (Probe.representative h p 0 ρ) =
      Probe.representative h p q ρ := by rw [magnetic_translate h p ha _ _ hρ, add_zero]
  exact (Radial.shiftLp_continuous (tangent h p ha) _).congr he

variable {p} (M : Unit.Model μ R p) (y : Place) {s t u v : ℝ}

theorem magnetic_continuous (hs : 0 < s) (ht : 0 < t) (ξ : GNS.space R) :
    Continuous fun x => magnetic h ha M x hs ht ξ := by
  let hη := tangent h p ha
  let L := (M.receiveIso hη (-s)).toContinuousLinearMap.adjoint
  have hq : Continuous (join 0) :=
    Diamond.Domain.Magnetic.Plane.continuous_join.comp (continuous_const.prodMk continuous_id)
  have hp := lt_min hs ht
  exact L.continuous.comp (multiplier_continuous ((magnetic_shell_continuous h p ha hp).comp hq)
    (fun x => magnetic_shell_bound h p ha (join 0 x) hp) (fun x => magnetic_cap h p _ hp)
    (M.receiveIso hη t ξ))

theorem magnetic_hermitian (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪ξ, magnetic h ha M y hs ht η⟫_ℂ = conj ⟪η, magnetic h ha M y ht hs ξ⟫_ℂ := by
  have hp := lt_min hs ht
  have he := magnetic_reflect h p ha y hp
  rw [magnetic_eq h ha M y ht hs hp (min_comm s t).le, magnetic,
    segment_reflect M _ _ (c := 1) (by rw [he, one_smul]), Complex.ofReal_one, one_mul, neg_neg]

theorem magnetic_adjoint (hs : 0 < s) (ht : 0 < t) :
    (magnetic h ha M y hs ht).adjoint = magnetic h ha M y ht hs := by
  refine ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, magnetic_hermitian h ha M y ht hs, inner_conj_symm]

theorem magnetic_shorten (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hus : u ≤ s) (hvt : v ≤ t) (ξ η : GNS.space R) :
    ⟪ξ, magnetic h ha M y hs ht η⟫_ℂ =
      ⟪(timeHeat R).T (s-u) ξ, magnetic h ha M y hu hv ((timeHeat R).T (t-v) η)⟫_ℂ := by
  have hl := Probe.representative_shell h p (join 0 y)
  have hp := lt_min hu hv
  have hr := half_pos hp
  have hb := half_lt_self hp
  have h₁ := shell_above hl hr (l := -u) (by
    rw [join_zero, zero_sub, neg_neg]
    exact hb.trans_le (min_le_left _ _))
  have h₂ := shell_below hl hr (r := v) (by
    rw [join_zero, sub_zero]
    exact hb.trans_le (min_le_right _ _))
  rw [magnetic_eq h ha M y hs ht hr (hb.le.trans (min_le_min hus hvt)),
    magnetic_eq h ha M y hu hv hr hb.le,
    segment_left M _ _ (neg_le_neg hus) (by linarith) h₁, show -u - -s = s-u by ring,
    segment_right M _ _ (by linarith) hvt h₂]

theorem magnetic_compatible (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    {ξ η ξ' η' : GNS.space R}
    (hx : (timeHeat R).T s ξ = (timeHeat R).T u ξ')
    (hy : (timeHeat R).T t η = (timeHeat R).T v η') :
    ⟪ξ, magnetic h ha M y hs ht η⟫_ℂ = ⟪ξ', magnetic h ha M y hu hv η'⟫_ℂ := by
  have hx' := heat_cancel (lt_min hs hu) (min_le_left _ _) (min_le_right _ _) hx
  have hy' := heat_cancel (lt_min ht hv) (min_le_left _ _) (min_le_right _ _) hy
  rw [magnetic_shorten h ha M y hs ht (lt_min hs hu) (lt_min ht hv)
      (min_le_left _ _) (min_le_left _ _),
    magnetic_shorten h ha M y hu hv (lt_min hs hu) (lt_min ht hv)
      (min_le_right _ _) (min_le_right _ _), hx', hy']

end StressTensor.IsingIII.RealTime.Chain
end
