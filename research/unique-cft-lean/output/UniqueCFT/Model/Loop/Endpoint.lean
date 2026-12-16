module

public import UniqueCFT.Model.AngularInput
public import UniqueCFT.Model.WindowLower
public import UniqueCFT.Lattice.Loop.RetainedQuiet
public import UniqueCFT.Lattice.Loop.ShapeBudget

/-! A quiet endpoint of the magnetic orbit is tested on the same
reconstructed field as the physical strip. The localized comparison
and the aperture shift require no new subsequence of fields. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.AngularInput

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Entropy.Sweep.Inner.Saturation Selection Selection.Loop Selection.FiniteArm GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {Δ : ℝ} {k T L : ℕ → ℕ}
    {P : AngularProfile} {I : ℝ → ℝ → ℝ → ℝ} {Z : ℕ → MotionPoint → ℝ}
    (h : AngularInput ν P I Z) (hr : Reserve P.p h.reserve P.η) (hp : P.p ≤ 1/12)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence P.table T L k t)
    (hm : Tendsto (magneticOrbit ν p ∘ t) atTop (𝓝 (lawProfile μ)))
    (hs : IsScaleCovariant μ Δ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (hy : ENNReal.ofReal (physicalStrip μ 1 / 2) ≤
      contactSlope (relativeCut (GNS.vacuum R) (planeNet (completedGround hμ hR).net) 1))

include h hr hk ht hm hs hμ hR

/-- The stationary comparison determines the unit contact slope and
all fixed finite-arm readings on this very sequence. -/
theorem quiet_saturation (hu : ENNReal.ofReal (physicalStrip μ 1 / 2) ≤
    contactSlope (relativeCut (GNS.vacuum R) (planeNet (completedGround hμ hR).net) 1)) :
    let q := netContact (GNS.vacuum R) (planeNet (completedGround hμ hR).net) 1
    armSlope q = physicalStrip μ 1 / 2 ∧
    Saturated (timeMeasure P.α) (fun j s => maskedArms ν
      (retainedWeight P.p h.reserve (P.scale (k j))) (t j+s)) q := by
  have hf := (isSubsequentialScalingLimit_iff_magneticOrbit ht.time).mpr hm
  have hw := (GNS.physical_window_trials hμ hR hf (tendsto_exp_atTop.comp ht.time)
    (Eventually.of_forall fun j => exp_neg (t j))).2
  rw [← GNS.reconstructed_plane hμ hR] at hw
  have hx := (physical_strip ν p).shift_fixed ht.time hm hs
  have hg := GNS.completed_rigid hμ hR
  have hc := fun r (_ : 0 < r) => GNS.completed_cover hμ hR r
  have hv := (GNS.vacuum_information R).unit
  obtain ⟨_,_,hd,_,_,hl⟩ := h.lower
  have he := hw.quiet_unit hv (GNS.completed_local hμ hR) hc (GNS.reconstructed_scale hμ hR hs)
    hk ht hr h.transport hl hd hx hg hu
  exact ⟨he,hw.quiet_saturated hv (GNS.completed_local hμ hR) hc
    (GNS.reconstructed_scale hμ hR hs) hk ht hr h.transport hl hd hx hg he⟩

include hy in
/-- The same comparison restores the unmasked finite contacts and
half arms. Only the loss of one unit arm is used here. -/
theorem quiet_restored {δ K : ℝ} (hl : PolygonLoss ν P.α P.p h.reserve P.η δ K)
    (hd : 0 < δ) (hK : 0 ≤ K) :
    Restored ν P.α t (netContact (GNS.vacuum R) (planeNet (completedGround hμ hR).net) 1) := by
  obtain ⟨_,hu⟩ := h.quiet_saturation hr hk ht hm hs hμ hR hy
  have hi (j : ℕ) : Integrable (fun s => cutSlope ν
      (retainedMask P.p h.reserve (P.scale (k j))) (t j+s)) (timeMeasure P.α) :=
    (timeMeasure.integrable_iff P.kernel _).mpr
      ((hr.retained (P.admissible _)).slope_weighted ν P.kernel _)
  have hv := smooth_of_L1
    (F := fun j => cutSlope ν (retainedMask P.p h.reserve (P.scale (k j))))
    (t := t) P.kernel hi hu.slope
  exact hu.restore_of_polygon hr P.kernel (fun j => P.admissible _)
    ((P.small.mono_right nhdsWithin_le_nhds).comp hk) hl hd hK
    (hv.eventually_le_const (lt_add_one _))

include hp

include hy in
theorem quiet_retained_of_lower : RetainedLimit ν P h.reserve t := by
  obtain ⟨he,hu⟩ := h.quiet_saturation hr hk ht hm hs hμ hR hy
  have hx := (physical_strip ν p).shift_fixed ht.time hm hs
  rw [← he] at hx
  obtain ⟨_,_,hd,_,_,hl⟩ := h.lower
  exact RetainedLimit.of_saturated hr hp hl hd ht.time hk hu hx

theorem quiet_retained_of_row {r b : ℝ} (ha : 0 < r)
    (q : Row (completedGround hμ hR).net (GNS.vacuum R)
      (netContact (GNS.vacuum R) (planeNet (completedGround hμ hR).net) r) r b
        (bandRate (GNS.vacuum R) (completedGround hμ hR).net (2*r))) (hq : q.Tests) :
    RetainedLimit ν P h.reserve t :=
  h.quiet_retained_of_lower hr hp hk ht hm hs hμ hR (GNS.contact_lower_of_row hμ hR hs ha q hq)

theorem quiet_retained_of_rows (hu : HasRows (GNS.vacuum R) (completedGround hμ hR).net) :
    RetainedLimit ν P h.reserve t :=
  h.quiet_retained_of_lower hr hp hk ht hm hs hμ hR (GNS.reconstructed_contact_lower hμ hR hs hu)

theorem quiet_retained (hsat : NetSaturation (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
    (bandRate (GNS.vacuum R) (completedGround hμ hR).net)) : RetainedLimit ν P h.reserve t := by
  have he := (GNS.completed_local hμ hR).straight (GNS.vacuum_information R).unit
    (GNS.completed_rigid hμ hR) (GNS.completed_cover hμ hR 1)
  have hu := slope_unit_le (GNS.vacuum_information R).unit he
  rw [GNS.reconstructed_slope hμ hR hs hsat] at hu
  exact h.quiet_retained_of_lower hr hp hk ht hm hs hμ hR hu

include hy in
theorem plane_budget {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {d : LoopData P (planeEntropy ν) (log 2)}
    (hl : Q.localRadii) (hi : Q.innerSupport) (ha : AngularProbe.ArmBudget ν P h.reserve)
    (hg : Q.ShapeBudget d t) : Q.PlaneBudget d t :=
  hg.of_retained hl hi ha (h.quiet_retained_of_lower hr hp hk ht hm hs hμ hR hy)

end UniqueCFT.AngularInput
end
