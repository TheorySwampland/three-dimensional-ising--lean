module

public import UniqueCFT.Model.Loop.Splice.Wall
public import UniqueCFT.Model.Loop.Splice.Bound
public import UniqueCFT.Lattice.Loop.Splice.Enlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare each lattice reading with a pair of larger windows
chosen on a regular scale. The physical estimate is uniform in the
geometry, whereas the selected scale may depend on that geometry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse Metric
open Entropy.Sweep.Inner.Saturation GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α η ε : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α t) (hα : 0 < α)

include h hα

theorem compact_splice (hη : 0 < η) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ v, FixedArmLimit hμ hR α v →
      (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
      ∀ (g : Anchor.Bend) (r : ℝ), Splice.Guard g r b →
      ∃ᶠ L in atTop, ∀ᶠ n in atTop,
        Curve.reading (planeEntropy ν) (exp (v n)) (ball 0 r)
          (Splice.tail g r b L) (Splice.head g r b) < η*b := by
  obtain ⟨_,hs⟩ := h.scale
  have hf := GNS.reconstructed_fractional hμ hR hs
  obtain ⟨k,hk,hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.short_wings hα hf (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) Splice.curvature_pos.le)
      (show 0 < η/4 by positivity))
  change 0 < k at hk
  filter_upwards [Ioc_mem_nhdsGT (show 0 < k/4 by positivity)] with b hb v hv ha g r hg
  have hb' : 2*b ∈ Ioo 0 k := by constructor <;> linarith only [hb.1,hb.2,hk]
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop (4*r)] with L hL
  obtain ⟨c,⟨q⟩⟩ := hg.series hL
  obtain ⟨ρ,hρ,ht⟩ := q.selected hv hα ha
  let w := q.wall ρ hρ
  have hw := Splice.compact_windows g hg.reserve.pos b L
  have hm := hc hb' r 1 hg.reserve.pos ⟨zero_lt_one,le_rfl⟩ w.V w.U
    w.windows.right w.windows.left w.windows.right_bound w.windows.left_bound
    (q.back ρ hρ) (q.front ρ hρ)
  have hq := (ENNReal.le_ofReal_iff_toReal_le ht.1
    (show 0 ≤ η/4*1*(2*b) from mul_nonneg (by positivity) hb'.1.le)).mp hm
  have hl := ht.2.eventually_lt_const (hq.trans_lt
    (show η/4*1*(2*b) < η*b by linarith only [mul_pos hη hb.1]))
  filter_upwards [hl] with n hn
  exact (Curve.reading_mono (planeEntropy_submodular ν) (exp_pos (v n))
    hw.base_window hw.left_window hw.right_window w.windows.right_window
    w.windows.left_window w.windows.gap.symm (q.second ρ hρ) (q.first ρ hρ)).trans_lt hn

theorem splice_estimate (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ v, FixedArmLimit hμ hR α v →
      (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
      Splice.Estimate ν v ε b := by
  filter_upwards [h.compact_splice hα (show 0 < ε/3 by positivity),self_mem_nhdsWithin]
    with b hc (hb : 0 < b) v hv ha g r hg
  have hn : Tendsto (fun n => exp (v n)) atTop atTop := tendsto_exp_atTop.comp hv.late
  rw [show ε*b = 3*(ε/3*b) by ring]
  exact hg.bound_tight ν hn (fun _ => exp_pos _) (by positivity) (hc v hv ha g r hg)

end UniqueCFT.FixedArmLimit
end
