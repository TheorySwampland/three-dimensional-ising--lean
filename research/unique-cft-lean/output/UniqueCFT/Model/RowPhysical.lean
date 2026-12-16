module

public import UniqueCFT.Model.RailTube
public import UniqueCFT.Model.RowEstimate
public import UniqueCFT.Model.CappedData
public import UniqueCFT.Entropy.FiniteArm.Extension

/-!
# From guarded replacements to physical rows

Use the finite contact comparison only for the straight-arm bound.
All words, both marked and unmarked, use a common set of radii where
arbitrary guarded profiles can be inserted. The contact coefficient
can vary freely with the radius.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Set Entropy Entropy.Pulse Entropy.Sweep Entropy.PulseWord.Algebra
open Geometry.Wedge Geometry.Pulse GNS.Spectrum Modular.Inclusion
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Entropy.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H}

def StageRows (K : Kinematics G) (v : Vacuum G.vacuum) (r : ℝ) : Prop :=
  ∀ {w τ k : ℝ} (s : Speed r w τ k)
    (V : RailMotion G.net G.vacuum r) (c : DiskSeam (V.frames K.system w τ k) r)
    (d : RailSchedule G.net G.vacuum r),
    FiniteArm.FiniteContact G.net G.vacuum r → Gluing G.net r w τ k → TubeDuality G.net s →
    (∀ l : PulseWord.Path, CapSeams G.net (2*r) (duration w l) ∧
      ∀ z : Rails (2*r) (duration w l), z.Guarded →
        (G.net.alg z.capped).commutant = exterior G.net z) →
    Stages c V s d v

end Entropy.Pulse

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {R : WightmanFamily 2}

namespace GNS

variable {mesh : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R)

theorem completed_arm {r g : ℝ}
    (he : ContactBound (vacuum R) (planeNet (completedGround hμ hR).net) r g) :
    ArmLaw (netContact (vacuum R) (planeNet (completedGround hμ hR).net) r) (max 0 g) := by
  have hv := (vacuum_information R).unit
  apply ((completed_local hμ hR).straight hv (completed_rigid hμ hR)
    (completed_cover hμ hR r)).armLaw hv (le_max_left 0 g)
  intro u v hu hv
  exact (he u v hu hv).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_max_right 0 g) (le_min hu.le hv.le)))

theorem trial_rows_of_stages
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))
    (hcmp : ∀ r : ℝ, 0 < r → Pressure.Budget.Comparison (completedGround hμ hR) (2*r))
    (hb : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      ∃ g, ContactBound (vacuum R) (planeNet (completedGround hμ hR).net) r g ∧
      ∀ d : RailSchedule (completedGround hμ hR).net (vacuum R) r,
        ∃ φ, Pulse.Short.Budget d (vacuum_information R) φ)
    (hs : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      StageRows (completedKinematics hμ hR) (vacuum_information R) r) :
    TrialRows hμ hR := by
  let C := completed_cuts hμ hR hc
  have ha := completed_capped_ae hμ hR C hc (fun j _ => SharedRows.step j)
    (fun _ => monotoneOn_const)
  rw [TrialRows,← reconstructed_strip hμ hR]
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hb,hs,ae_restrict_of_ae ha,
    ae_restrict_of_ae (completed_step_duality hμ hR hc),
    ae_restrict_of_ae (completed_disk_seams hμ hR hc)] with r hr hprice hstage hcap ht hd
  let V := completed_rail_motion hμ hR r
  have d := completed_rail_schedule hμ hR hc r (hcmp r hr)
  obtain ⟨g,hg,hb⟩ := hprice
  obtain ⟨φ,hφ⟩ := hb d
  have ha := completed_arm hμ hR hg
  have hf : FiniteArm.FiniteContact (completedGround hμ hR).net (vacuum R) r :=
    ⟨FiniteArm.Law.of_armLaw ha,fun _ _ hu hv => hg.finite hu hv⟩
  refine SharedRows.of_budget hr V ha hφ
    (completed_line hμ hR d (vacuum_information R) hr) ?_
  intro n hn j
  let s := SharedRows.speed (R := r) hr hn j
  let u := V.frames (completedKinematics hμ hR).system (SharedRows.step j)
    (SharedRows.shoulder n) (SharedRows.velocity r n)
  have hgl := completed_gluing hμ hR s u
  have hdu : TubeDuality (completedGround hμ hR).net s := ht j _ _ s d V
  have he := SharedRows.margin (R := r) hr hn
  have h₀ : Stages (hd _ _ _ s V u) V s d (vacuum_information R) :=
    hstage s V (hd _ _ _ s V u) d hf hgl hdu
      (hcap hr j s.step.le d V)
  exact h₀.tested hφ hgl hdu hg he

end GNS

end UniqueCFT
end
