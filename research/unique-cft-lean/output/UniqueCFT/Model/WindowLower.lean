module

public import UniqueCFT.Model.WindowSlope
public import UniqueCFT.Model.Ray
public import UniqueCFT.Lattice.Loop.RetainedLower
import Mathlib.Tactic.FieldSimp

/-! The strip supplies a lower bound at a dilation-fixed law from just
one pulse row. The contact slope is an extended nonnegative real. No
equality of the strip and disk budgets is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Inner Entropy.Sweep.Inner.Saturation
open Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {R : WightmanFamily 2} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
    (hs : IsScaleCovariant μ Δ)

include hs

theorem contact_lower_of_row {r L : ℝ} (hr : 0 < r)
    (q : Row (completedGround hμ hR).net (vacuum R)
      (netContact (vacuum R) (planeNet (completedGround hμ hR).net) r) r L
        (bandRate (vacuum R) (completedGround hμ hR).net (2*r))) (hq : q.Tests) :
    ENNReal.ofReal (physicalStrip μ 1 / 2) ≤
      contactSlope (relativeCut (vacuum R) (planeNet (completedGround hμ hR).net) 1) := by
  let v := vacuum_information R
  rw [← relativeCut_fixed v.unit (reconstructed_scale hμ hR hs) hr]
  by_cases ht : contactSlope
      (relativeCut (vacuum R) (planeNet (completedGround hμ hR).net) r) = ⊤
  · rw [ht]
    exact le_top
  have hn := (completed_local hμ hR).straight v.unit (completed_rigid hμ hR)
    (completed_cover hμ hR r)
  obtain ⟨hl,he⟩ := relativeCut_identify hn v.unit hr ht
  have hb := (q.pulseRow_of_tests v (completedGround hμ hR).locality
    (completed_reflection hμ hR) hq hl).strip_le_slope v hl
  rw [reconstructed_strip,(physical_strip ν p).fixed hμ hs (mul_pos two_pos hr)] at hb
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  exact (show physicalStrip μ 1 / 2 = r * (physicalStrip μ 1 / (2*r)) by field_simp).trans_le
    (mul_le_mul_of_nonneg_left hb hr.le)

theorem reconstructed_contact_lower (hu : HasRows (vacuum R) (completedGround hμ hR).net) :
    ENNReal.ofReal (physicalStrip μ 1 / 2) ≤
      contactSlope (relativeCut (vacuum R) (planeNet (completedGround hμ hR).net) 1) := by
  obtain ⟨s,L,q,hq⟩ := (Selection.ae_exp_iff.mpr hu).exists
  exact contact_lower_of_row hμ hR hs (Real.exp_pos s) q hq

end UniqueCFT.GNS
end
