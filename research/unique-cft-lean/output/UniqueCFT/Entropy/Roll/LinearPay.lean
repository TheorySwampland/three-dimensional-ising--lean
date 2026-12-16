module

public import UniqueCFT.Entropy.Roll.LinearGain
public import UniqueCFT.Geometry.Roll.LinearArea

/-! Terminal payment for all exposed arcs selected in the straight
sweep, with the same probe along the whole history. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real MeasureTheory Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {R κ h η M : ℝ} {A B W : Set ℂ} {S : Finset Site → ℝ}

theorem cmi_integral (S : Finset Site → ℝ) (ha : Window A) (hb : Window B) (hw : Window W) :
    (∫ ω, cmi S (sites ω A) (sites ω B) (sites ω W) ∂law) =
      conditional (planeReading S) B A W := by
  have hi := integrable_sites S (ha.union hb)
  have hj := integrable_sites S (hb.union hw)
  have hk := integrable_sites S hb
  have hl := integrable_sites S ((ha.union hb).union hw)
  have hp : Integrable (fun ω => S (sites ω (A ∪ B)) + S (sites ω (B ∪ W))) law := hi.add hj
  have hq : Integrable (fun ω =>
      S (sites ω (A ∪ B)) + S (sites ω (B ∪ W)) - S (sites ω B)) law := hp.sub hk
  rw [conditional,union_comm B A,planeReading_eq (ha.union hb),planeReading_eq (hb.union hw),
    planeReading_eq hb,planeReading_eq ((ha.union hb).union hw)]
  unfold Sweep.average
  rw [← integral_add hi hj,← integral_sub hp hk,← integral_sub hq hl]
  apply integral_congr_ae
  filter_upwards with ω
  rw [cmi,sites_union (ha.union hb).bounded hw.bounded,sites_union ha.bounded hb.bounded,
    sites_union hb.bounded hw.bounded]

namespace Run

variable (g : Run R κ h)
include g

theorem amount_integrable (hs : StripEntropy S M) (hη : 0 < η) (hw : Window W) :
    IntegrableOn (amount S R κ W) (region R κ h η) := by
  have : IsFiniteMeasure (volume.restrict (region R κ h η)) :=
    isFiniteMeasure_restrict.mpr (g.window_region hη).bounded.measure_lt_top.ne
  apply Integrable.of_bound (measurable_amount S R g.slope.1.le hw).aestronglyMeasurable (2*M)
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact amount_bound hs.site R κ W z

theorem pay (hs : StripEntropy S M) (hη : 0 < η)
    (hw : Window W) (hd : Disjoint (swept R κ h \ closedBall 0 R) W) :
    IntegrableOn (fun s => ∫ θ in sector κ η, live R κ s * (sin θ-κ) *
      amount S R κ W (mark R κ s θ)) (Ioo 0 h) ∧
    (∫ s in Ioo 0 h, ∫ θ in sector κ η, live R κ s * (sin θ-κ) *
      amount S R κ W (mark R κ s θ)) ≤
      conditional (planeReading S) (ball 0 R) (swept R κ h) W := by
  have hp := g.integral_region hη (g.amount_integrable hs hη hw)
  have hq := g.amount_le_cmi hs hη hw hd
  rw [cmi_integral S (window_wing R g.slope.1.le h) (window_ball 0 R) hw,
    conditional,union_comm,initial_union g.duration] at hq
  rw [conditional,union_eq_self_of_subset_left (initial_disk g.duration)]
  exact ⟨hp.1,hp.2.symm.le.trans hq⟩

end Run
end UniqueCFT.Geometry.Roll.Linear
end
