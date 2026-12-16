module

public import UniqueCFT.Entropy.Repair.Warp.History
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same-sign comparison in the physical angle, and the exact
integral of its nonnegative majorant on the sampled lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Real Filter Metric MeasureTheory Sweep Sweep.Anchor Geometry Geometry.FourArc
open Geometry.RepairArc
open BackPlace (Controls)
open scoped ENNReal

variable {g : Bend} {r R s x β b ρ a N ψ φ : ℝ} {S : Finset Site → ℝ} {M : ℝ}

theorem measurable_bill (h : Controls g β b ρ) (hn : 0 < N) (S : Finset Site → ℝ) :
    Measurable (bill g S ρ N) := by
  have ha := (active_window g).magnify hn
  exact ((Order.measurable_loss (byTime (time g N) (measurable_time g N)) S ha
    ((first_window g).magnify hn) ((last_window h).magnify hn)).ennreal_ofReal).indicator
      ha.measurable

theorem bill_integral (h : Controls g β b ρ) (hn : 0 < N)
    (hs : StripEntropy S M) (he : ExteriorDecay S) :
    (∫⁻ z, bill g S ρ N z) = ENNReal.ofReal
      (exchange S (magnify N (active g)) (magnify N (first g)) (magnify N (last g ρ))) := by
  obtain ⟨hab,had,hbd⟩ := separated h
  have ha := (active_window g).magnify hn
  have hb := (first_window g).magnify hn
  have hd := (last_window h).magnify hn
  let o := byTime (time g N) (measurable_time g N)
  have hp := o.loss_nonneg hs.submod hs.site ha hb hd
    (Curve.scaled_disjoint hn hab) (Curve.scaled_disjoint hn had) (Curve.scaled_disjoint hn hbd)
  rw [bill,lintegral_indicator ha.measurable,←o.loss_integral hs.submod hs.translate hs.site
    he ha hb hd (Curve.scaled_disjoint hn hab) (Curve.scaled_disjoint hn had)]
  exact (ofReal_integral_eq_lintegral_ofReal (o.integrable_loss hs.site ha hb hd)
    (.of_forall hp)).symm

theorem center_ray (s γ t : ℝ) :
    RepairArc.chart s γ (RepairArc.ray s t) = RepairArc.ray s (t-γ) := by
  rw [chart_eq]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,CapGraph.turn_re,CapGraph.turn_im,
      RepairArc.ray,cos_neg,sin_neg,sin_sub,cos_sub] <;> ring

namespace Section

variable (h : Section g r R s x β b ρ a)
include h

theorem target (hn : 0 < N) (hφ : φ ∈ Ioo 0 (2*β))
    (ht : RepairArc.sweep r β φ ∈ Ioo 0 (β/2)) :
    center s (theta r g.α) N (N • bend (g.tip r φ)) =
      -Shoulder.point (N*s) β (Shoulder.rise (N*s) (RepairArc.sweep r β φ)) := by
  have hh : g.α = 3*β := by linarith only [h.control.opening.angle]
  have hc : g.α-φ ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [hh,hφ.1,hφ.2],by linarith only [h.angle.2,hφ.1]⟩
  have hb : β < π := by linarith only [h.control.angle_small,Real.two_le_pi]
  have hw : RepairArc.sweep r β φ ∈ Icc 0 β :=
    ⟨ht.1.le,by linarith only [ht.1,ht.2]⟩
  have hu : bend (g.tip r φ) = RepairArc.ray s (theta r (g.α-φ)) :=
    h.first.symm ▸ bend_tip h.small hc
  rw [Shoulder.point_rise (mul_pos hn h.s_pos).le hb hw,center_scale,hu,center_ray,hh,
    show theta r (3*β-φ)-theta r (3*β) = -RepairArc.sweep r β φ from
      (neg_sub _ _).symm]
  apply Complex.ext <;> simp [RepairArc.ray,asComplex,Shoulder.rise] <;> ring

theorem amount (hn : 0 < N) (ha : Ordered a) (hs : Submodular S) (hm : SiteBound S M)
    (hψ : ψ ∈ Icc (π/4) (π/2)) (hφ : φ ∈ Ioo 0 (2*β))
    (ht : RepairArc.sweep r β φ ∈ Ioo 0 (β/2)) :
    ENNReal.ofReal |readAt S (lowerSide N (x-2*s) s ψ) (N*s) β (RepairArc.sweep r β φ) -
      readAt S (startSide (FourArc.region (N*(x-2*s)) (N*s) a) N (x-2*s) s a)
        (N*s) β (RepairArc.sweep r β φ)| ≤
      bill g S ρ N (N • bend (RepairArc.ray r (3*β-φ))) := by
  obtain ⟨hz,he⟩ := h.active_tip hφ
  have hc := h.compare hn (h.lower hn hψ) (h.start hn ha) hz.1 he hs hm
  have hy : N • bend (g.tip r φ) ∈ magnify N (active g) :=
    mem_image_of_mem _ (mem_image_of_mem _ hz)
  rw [h.target hn hφ ht] at hc
  rw [show 3*β = g.α by linarith only [h.control.opening.angle],bill,
    show RepairArc.ray r (g.α-φ) = g.tip r φ from rfl,indicator_of_mem hy]
  exact ENNReal.ofReal_le_ofReal hc

end Section
end UniqueCFT.Entropy.Repair.Warp
end
