module

public import UniqueCFT.Entropy.Splice.Inward.Sample
public import UniqueCFT.Lattice.Loop.Splice.Inward.Charge
public import UniqueCFT.Model.Loop.Collar
public import UniqueCFT.Model.Fractional
import Mathlib.Tactic.Positivity

/-! A common small-angle estimate for a reversed-curvature contact.
The transverse reconstruction uses the narrow conditioned gap. It
is reassigned to the wings only in the limiting field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse Splice.Inward GNS.Spectrum
open Filter MeasureTheory Set Real
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α ε : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

def InwardTransfer (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (v : ℕ → ℝ) (r b s d : ℝ) : Prop :=
  ∃ᶠ L in atTop, Curve.Transfers (planeEntropy ν) (exp ∘ v) (GNS.vacuum R)
    (planeNet (completedGround hμ hR).net) (ground r b s d L) (right r b s d) (left r b s d L)

theorem inward_of_transfer (h : FixedArmLimit hμ hR α t) (hα : 0 < α) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ {v : ℕ → ℝ} {r s d : ℝ} {A B V : Set ℂ},
      Place r b s d A B V → Window A → Window B → Window V →
      InwardTransfer hμ hR v r b s d → ∀ᶠ n in atTop,
        Curve.reading (planeEntropy ν) (exp (v n)) B A V < ε*b := by
  obtain ⟨_,hs⟩ := h.scale
  have hf := GNS.reconstructed_fractional hμ hR hs
  filter_upwards [h.short_wings hα hf Splice.curvature_pos.le (half_pos he),self_mem_nhdsWithin]
    with b hc (hb : 0 < b) v r s d A B V hp ha hB hv ht
  obtain ⟨L,hL,hh⟩ := (Filter.Frequently.and_eventually ht (hp.reading ha hB hv)).exists
  have hw := Splice.windows hp.radius b L
  have hd : (1:ℝ) ∈ Ioc 0 (1:ℝ) := ⟨zero_lt_one,le_rfl⟩
  have hm := hc r 1 hp.radius hd _ _ hw.left hw.right hw.left_bound hw.right_bound
    (Splice.backward_subset _ _ _) (Splice.forward_subset _ _)
  have hq := (ENNReal.le_ofReal_iff_toReal_le hL.1
    (show 0 ≤ ε/2*1*b by positivity)).mp ((charge_bound (GNS.vacuum_information R).unit
      (GNS.completed_local hμ hR) (GNS.completed_cover hμ hR 1)
      (GNS.completed_rigid hμ hR) hp.radius b s d L).trans hm)
  rw [mul_one] at hq
  filter_upwards [hL.2.eventually_lt_const
    (hq.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hb))] with n hn
  exact (hh (planeEntropy_submodular ν) (exp_pos _)).trans_lt hn

end UniqueCFT.FixedArmLimit
end
