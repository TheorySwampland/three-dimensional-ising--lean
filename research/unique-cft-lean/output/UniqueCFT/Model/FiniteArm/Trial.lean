module

public import UniqueCFT.Model.FiniteArm.Physical
public import UniqueCFT.Model.FiniteArm.Dyadic
public import UniqueCFT.Model.FiniteArm.Window

/-! Almost every radius of a bounded realization has finite spatial
contacts and the exact three-arm law. At each such radius, the same
completed net supports all dyadic step sizes and speed margins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Entropy Entropy.FiniteArm Entropy.Pulse Entropy.Sweep
open Geometry.Wedge Geometry.Pulse Modular.Table GNS.Spectrum ContactTransfer
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {φ : NormalizationTest} {t : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α p γ B D C : ℝ}
    (hμ : IsSubsequentialScalingLimit ν φ (fun i => exp (-(t i))) μ)
    (hR : IsWightmanReconstruction μ R)

theorem PolygonMean.contacts (ht : Tendsto t atTop atTop) (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (hB : 0 ≤ B)
    (hb : ∀ i, baseReading ν α p (t i) ≤ D) :
    ∀ᵐ s : ℝ, FiniteContact (completedGround hμ hR).net (GNS.vacuum R) (exp s) := by
  have hv := (GNS.vacuum_information R).unit
  have hx := GNS.completed_net_trials hμ hR ht
  have hn (s : ℝ) := (GNS.completed_local hμ hR).straight hv (GNS.completed_rigid hμ hR)
    (GNS.completed_cover hμ hR (exp s))
  have hu : ∀ j, armReading ν α 1 (t j) ≤ B*(1+D) := by
    intro j
    have hy := h 1 ⟨zero_lt_one,le_rfl⟩ (t j)
    rw [Real.one_rpow,mul_one] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hb j) _) hB)
  filter_upwards [hx,unitEnvelope_finite hα hu] with s hp hf
  refine ⟨law_of_unit hv ht (hn s) hp hf,?_⟩
  intro a b ha hb'
  let u := max a (exp s)
  have he : exp s ≤ u := le_max_right _ _
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (u/exp s) * unitEnvelope ν t s)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) ?_
  exact (cut_mono_left (hn s) hv ha hb' (le_max_left a (exp s))).trans
    ((hp.le_contactLimit ν hv (exp_pos _) ((exp_pos s).trans_le he) hb'
      tendsto_const_nhds (tendsto_exp_atTop.comp ht)).trans (contactLimit_unit ν t he hb'))

variable {G : ℝ → ℝ}
    (hc : IsolatedCost (GNS.vacuum R) (planeNet (completedGround hμ hR).net))
    (hcmp : ∀ r : ℝ, 0 < r → Pressure.Budget.Comparison (completedGround hμ hR) (2*r))
    (hb : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      ∀ d : RailSchedule (completedGround hμ hR).net (GNS.vacuum R) r,
        Pulse.Short.Budget d (GNS.vacuum_information R) G)
    (hs : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      StageRows (completedKinematics hμ hR) (GNS.vacuum_information R) r)
    (hd : ∀ᵐ s, FiniteContact (completedGround hμ hR).net (GNS.vacuum R) (exp s))

include hc hcmp hb hs hd

theorem table_step (n : ℕ) {m : ℕ} (hm : 0 < m) :
    TableStep (GNS.vacuum R) pulseCosts
      (netContact (GNS.vacuum R) (planeNet (completedGround hμ hR).net))
      (physicalStrip μ) (scaledFees G) 8 (dyadic n) (Geometry.Pulse.Short.fraction m) := by
  let D := GNS.completed_cuts hμ hR hc
  let f := fun (j : ℕ) (r : ℝ) => 2*dyadic j*r
  have ha := GNS.completed_capped_ae hμ hR D hc f movement_mono
  have hu := GNS.moving_tube_duality hμ hR hc f movement_mono
  have hw := GNS.completed_disk_seams hμ hR hc
  rw [← GNS.reconstructed_strip hμ hR]
  apply TableStep.of_short (GNS.vacuum_information R)
    (hd.mono fun _ h => h.law) (dyadic_pos n) (by norm_num)
  have hx := exp_quasiMeasurePreserving.ae (hb.and hs)
  have hy := exp_quasiMeasurePreserving.ae
    (ae_restrict_of_ae (ha.and (hu.and hw)))
  filter_upwards [hd,hx,hy] with u hfinite hfee hdata
  have hr := exp_pos u
  let V := GNS.completed_rail_motion hμ hR (exp u)
  have d := GNS.completed_rail_schedule hμ hR hc (exp u) (hcmp _ hr)
  have b := hfee.1 d
  let s := pulse_speed hr hm n
  let w := V.frames (completedKinematics hμ hR).system (f n (exp u)) (SharedRows.shoulder m)
    (SharedRows.velocity (exp u) m)
  have hg := GNS.completed_gluing hμ hR s w
  have ht : TubeDuality (completedGround hμ hR).net s := hdata.2.1 n _ _ s d V
  have h₀ : Stages (hdata.2.2 _ _ _ s V w) V s d (GNS.vacuum_information R) :=
    hfee.2 s V (hdata.2.2 _ _ _ s V w) d hfinite hg ht (hdata.1 hr n s.step.le d V)
  exact pulse_table hfinite.law b (GNS.completed_line hμ hR d (GNS.vacuum_information R) hr)
    hm (Tile.tested_of_finite hfinite h₀ hg ht b (SharedRows.margin hr hm))

end UniqueCFT.Selection.FiniteArm
end
