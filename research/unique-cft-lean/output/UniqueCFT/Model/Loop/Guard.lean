module

public import UniqueCFT.Model.Fractional
public import UniqueCFT.Model.Loop.Contract
public import UniqueCFT.Model.Loop.Bound
public import UniqueCFT.Geometry.Collar.Relative
public import UniqueCFT.Entropy.Collar.Dual
public import UniqueCFT.Entropy.Collar.Area
public import UniqueCFT.Conformal.Collar.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two guard arcs suppress the conditional reading of the
remaining thin annulus. On the reconstructed field this is uniform
over all radii. Passage back to the lattice requires only the
transferred charge at each individual pair of radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse Metric
open Geometry.Collar.Band Selection GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {s r τ η c ε : ℝ} (h : FixedArmLimit hμ hR α t)

include h

theorem fractional :
    PlanarFractional (GNS.vacuum R) (planeNet (completedGround hμ hR).net) := by
  obtain ⟨_,hs⟩ := h.scale
  exact GNS.reconstructed_fractional hμ hR hs

theorem guard_charge (hg : Geometry.Collar.Band.Thin s r τ η c) :
    Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (base s r τ η)
      (Geometry.Collar.Band.openWing s r τ η false) (Geometry.Collar.Band.openWing s r τ η true) ≤
      cutContact (GNS.vacuum R) (planeNet (completedGround hμ hR).net) 1 0
        (length s r η) (length s r η) := by
  have hm := GNS.completed_local hμ hR
  have hn : (base s r τ η).Nonempty :=
    ⟨0,ball_base _ _ _ _ (mem_ball_self hg.inner)⟩
  exact hg.charge_le (GNS.vacuum_information R) hm h.fractional
    (Isolated.planeNet_openLimit _) (GNS.completed_cover hμ hR)
    (h.exact_inset hg.base_open hg.base_window.bounded hn hg.inset)
    (Curve.bounded_test (completedGround hμ hR) hm (hg.wing_open true) hg.windows.right_bound)

variable (hα : 0 < α)
include hα

theorem guard_small (ht : τ ∈ Ioo (0:ℝ) 1) (hη : 0 < η) (hl : -1 < τ-η)
    (hu : τ+η < 1) (he : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ s > 0,
      Curve.charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (base s ((1+x)*s) τ η)
        (Geometry.Collar.Band.openWing s ((1+x)*s) τ η false)
        (Geometry.Collar.Band.openWing s ((1+x)*s) τ η true) ≤ ENNReal.ofReal (ε*x) := by
  obtain ⟨c,hc,heq⟩ := exists_shift ht
  have hC : 0 < 64/η := by positivity
  have hn := h.small hC
  filter_upwards [eventually_thin hc heq hη hl hu,self_mem_nhdsWithin,
    hn.eventually_lt_const (div_pos he hC)]
    with x hx (hp : 0 < x) hm s hs
  have hg := hx s hs
  refine (h.guard_charge hg).trans ?_
  rw [← (h.contact_bound hα).ofReal_netContact hg.length_pos hg.length_pos]
  apply ENNReal.ofReal_le_ofReal
  have hb := length_relative hη hp hs
  have hs' := h.thin ⟨hg.length_pos.le,hb⟩ ⟨hg.length_pos.le,hb⟩
  have h₂ := mul_le_mul_of_nonneg_left hm.le hg.length_pos.le
  refine hs'.trans (h₂.trans ?_)
  calc
    _ ≤ 64/η*x * (ε/(64/η)) := mul_le_mul_of_nonneg_right hb (div_pos he hC).le
    _ = _ := by field_simp

theorem guard_reading (ht : τ ∈ Ioo (0:ℝ) 1) (hη : 0 < η) (hl : -1 < τ-η)
    (hu : τ+η < 1) (he : 0 < ε)
    (hc : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ s > 0, Curve.Transfers (planeEntropy ν) (exp ∘ t)
      (GNS.vacuum R) (planeNet (completedGround hμ hR).net) (base s ((1+x)*s) τ η)
      (Geometry.Collar.Band.openWing s ((1+x)*s) τ η false)
      (Geometry.Collar.Band.openWing s ((1+x)*s) τ η true)) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ s > 0, ∀ᶠ j in atTop,
      Curve.reading (planeEntropy ν) (exp (t j)) (base s ((1+x)*s) τ η)
        (wing s ((1+x)*s) τ η true) (wing s ((1+x)*s) τ η false) ≤ ε*x := by
  filter_upwards [h.guard_small hα ht hη hl hu (half_pos he),hc,self_mem_nhdsWithin]
    with x hx hy (hp : 0 < x) s hs
  have hg : Valid s ((1+x)*s) τ η := ⟨hs,by linarith only [mul_pos hp hs],hη,hl,hu⟩
  have hh := (ENNReal.le_ofReal_iff_toReal_le (hy s hs).1
    (mul_pos (half_pos he) hp).le).mp (hx s hs)
  filter_upwards [(hy s hs).2.eventually_lt_const
    (hh.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hp))] with j hj
  rw [hg.remove_boundary (planeStripEntropy ν).site (exp_pos _)]
  exact hj.le

end UniqueCFT.FixedArmLimit
end
