module

public import UniqueCFT.Lattice.Loop.Splice.Short
public import UniqueCFT.Lattice.Loop.Splice.TightBound
public import UniqueCFT.Model.Loop.Collar
public import UniqueCFT.Model.Fractional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The small opening is chosen using the physical arm law only.
The lattice thresholds and the cutoff windows may depend on the
individual subsequence, opening and geometry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse Metric
open Entropy.Sweep.Inner.Saturation GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α ε : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

def SpliceTransfer (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (α : ℝ) : Prop :=
  ∀ v : ℕ → ℝ, FixedArmLimit hμ hR α v →
    (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
    ∀ (g : Anchor.Bend) (r b : ℝ), Splice.Guard g r b → ∃ᶠ L in atTop,
      Curve.Transfers (planeEntropy ν) (exp ∘ v) (GNS.vacuum R)
        (planeNet (completedGround hμ hR).net) (ball 0 r) (Splice.tail g r b L) (Splice.head g r b)

theorem splice_of_transfer (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (ht : SpliceTransfer hμ hR α) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ v, FixedArmLimit hμ hR α v →
      (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
      Splice.Estimate ν v ε b := by
  obtain ⟨_,hs⟩ := h.scale
  have hf := GNS.reconstructed_fractional hμ hR hs
  have he' : 0 < ε/6 := by positivity
  filter_upwards [h.short_wings hα hf Splice.curvature_pos.le he',self_mem_nhdsWithin]
    with b hc (hb : 0 < b) v hv ha g r hg
  have hn : Tendsto (fun n => exp (v n)) atTop atTop := tendsto_exp_atTop.comp hv.late
  rw [show ε*b = 3*(ε/3*b) by ring]
  apply hg.bound_tight ν hn (fun _ => exp_pos _) (by positivity)
  apply (ht v hv ha g r b hg).mono
  intro L hL
  have hw := Splice.compact_windows g hg.reserve.pos b L
  have hd : (1:ℝ) ∈ Ioc 0 (1:ℝ) := ⟨zero_lt_one,le_rfl⟩
  have hm := hc r 1 hg.reserve.pos hd _ _ hw.left hw.right hw.left_bound hw.right_bound
    (inter_subset_left.trans (Splice.backward_subset _ _ _))
    (inter_subset_left.trans (Splice.forward_subset _ _))
  have hq := (ENNReal.le_ofReal_iff_toReal_le hL.1
    (show 0 ≤ ε/6 * 1 * b by positivity)).mp hm
  exact hL.2.eventually_lt_const (hq.trans_lt (mul_lt_mul_of_pos_right
    (by linarith only [he]) hb))

end UniqueCFT.FixedArmLimit
end
