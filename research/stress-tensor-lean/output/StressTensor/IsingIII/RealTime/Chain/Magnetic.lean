module

public import StressTensor.IsingIII.RealTime.Translate
public import StressTensor.Shear.Fusion.Probe
import Mathlib.Tactic.Abel

/-! Magnetic point readings at fixed positive gaps. Translations act
on the magnetic shell in the original field unit. This follows by
pinching normalized probes before taking the exterior projection. -/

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
open UniqueCFT.Radial (shiftLp_add shiftLp_zero shift_ae)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {ρ : ℝ}

theorem probe_shift (v : Point 2) (f : RealTest) :
    Shear.Fusion.transport v one_pos f = f.compSubConstCLM ℝ v := by
  apply SchwartzMap.ext
  intro x
  simp only [Shear.Fusion.transport_apply, one_pow, inv_one, one_mul, one_smul,
    SchwartzMap.compSubConstCLM_apply]

theorem magnetic_translate (v q : Point 2) (hρ : 0 < ρ) :
    shiftLp (tangent h p ha) v (Probe.representative h p q ρ) =
      Probe.representative h p (v+q) ρ := by
  obtain ⟨f, hf⟩ := Shear.Fusion.exists_pinches q
  have hg := Shear.Fusion.pinch_transport hf v one_pos
  rw [one_smul] at hg
  have hp := Probe.representative_family h p
  obtain ⟨U, hu, hU⟩ := hf.forecast h (Probe.full h p) (Probe.scale h p) hp hρ
  obtain ⟨V, hv, hV⟩ := hg.forecast h (Probe.full h p) (Probe.scale h p) hp hρ
  have hη := tangent h p ha
  refine tendsto_nhds_unique_of_eventuallyEq
    (((shiftLp hη v).continuous.tendsto _).comp hu) hv ?_
  filter_upwards [hU, hV] with n h₁ h₂
  obtain ⟨_, F, hF, hfu⟩ := h₁
  obtain ⟨_, G, hG, hgv⟩ := h₂
  have he : shiftLp hη v F = G := by
    apply Lp.ext
    refine ((shift_ae hη v F).trans
      ((shift_preserving hη v).quasiMeasurePreserving.ae_eq_comp hF)).trans ?_
    refine EventuallyEq.trans ?_ hG.symm
    exact Eventually.of_forall fun ω => by
      simp only [Function.comp_apply, Coupling.shift_apply, probe_shift]
  subst G
  rw [Function.comp_apply, hfu, hgv, Joint.exterior, Joint.exterior,
    KernelScale.projection_exterior hη, KernelScale.projection_exterior hη,
    shiftLp_add, shiftLp_add, show -(v+q)+v = -q by abel]

theorem magnetic_cap (q : Point 2) (hρ : 0 < ρ) :
    Joint.Capped (μ := Probe.law μ p) (Probe.representative h p q ρ) :=
  (Probe.representative_shell h p q).bound _ hρ

variable {p} (M : Unit.Model μ R p) (y : Place) {s t l r : ℝ}

/-- Magnetic letter on exactly the same plane as the stress. -/
def magnetic (hs : 0 < s) (ht : 0 < t) : GNS.space R →L[ℂ] GNS.space R :=
  segment M (tangent h p ha) (magnetic_cap h p (join 0 y) (lt_min hs ht)) (-s) t

theorem magnetic_eq (hs : 0 < s) (ht : 0 < t) (hρ : 0 < ρ) (hle : ρ ≤ min s t) :
    magnetic h ha M y hs ht =
      segment M (tangent h p ha) (magnetic_cap h p (join 0 y) hρ) (-s) t := by
  rcases hle.eq_or_lt with he | he
  · subst ρ
    rfl
  refine ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => ?_
  rw [magnetic, segment_inner, segment_inner]
  apply Eq.symm
  refine multiplier_exchange _ _
    (fun _ hz => (Probe.representative_shell h p _).pair hρ he hz) ?_ ?_
  · exact record_mono (past_exterior y _) (receive_left M _ (neg_le_neg (min_le_left _ _)) _)
  · exact record_mono (future_exterior y _) (receive_right M _ (min_le_right _ _) _)

theorem magnetic_at (q : Point 2) (hl : l < q 0) (hr : q 0 < r)
    (hρ : 0 < ρ) (hle : ρ ≤ min (q 0 - l) (r - q 0)) :
    magnetic h ha M (foot q) (sub_pos.mpr hl) (sub_pos.mpr hr) =
      segment M (tangent h p ha) (magnetic_cap h p q hρ) l r := by
  rw [magnetic_eq h ha M _ _ _ hρ hle]
  have he := magnetic_translate h p ha (timeShiftVec 2 (q 0)) (join 0 (foot q)) hρ
  rw [place_time] at he
  rw [segment_translate M _ _ (magnetic_cap h p q hρ) he,
    show q 0 + -(q 0 - l) = l by ring, show q 0 + (r - q 0) = r by ring]

end StressTensor.IsingIII.RealTime.Chain
end
