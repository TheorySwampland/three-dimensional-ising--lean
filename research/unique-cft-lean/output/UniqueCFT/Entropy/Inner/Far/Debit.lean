module

public import UniqueCFT.Entropy.Inner.Far.Bearing
public import UniqueCFT.Entropy.Inner.Far.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The negative part of the four-window charge is paid by either
uncovered arm. On the common exposed arc one can also recover the
entire price for adjoining the other arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set Real Metric

variable {m r a p θ β l : ℝ} {z : ℂ}


open MeasureTheory Polygon
open scoped Classical

variable {S : Finset Site → ℝ} {M ξ w : ℝ} {P R : Set ℂ}

def armGain (S : Finset Site → ℝ) (P R : Set ℂ) (z : ℂ) :=
  rootCost S P z - rootCost S (P ∪ R) z

theorem charge_swap (S : Finset Site → ℝ) (P R : Set ℂ) (z : ℂ) :
    fourPrice S P R z = fourPrice S R P z := by
  rw [fourPrice,fourPrice,inter_comm,union_comm,add_comm]

theorem charge_left (h : StripEntropy S M) (hP : Window P) (hR : Window R) (hz : z ∉ P) :
    0 ≤ fourPrice S P R z + (rootCost S (P ∩ R) z - rootCost S P z) := by
  have hd : z ∉ P ∩ R := fun hz' => hz hz'.1
  unfold fourPrice delta
  by_cases ht : z ∈ R
  · simp only [ite_eq_right hz,ite_eq_left ht,ite_eq_right hd,
      ite_eq_left (show z ∈ P ∪ R from Or.inr ht)]
    linarith
  simp only [ite_eq_right hz,ite_eq_right ht,ite_eq_right hd,
    ite_eq_right (show z ∉ P ∪ R from not_or.mpr ⟨hz,ht⟩)]
  linarith only [rootCost_antitone h.submod h.site hR.measurable
    (hP.union hR).measurable subset_union_right z]

theorem charge_right (h : StripEntropy S M) (hP : Window P) (hR : Window R) (hz : z ∉ R) :
    0 ≤ fourPrice S P R z + (rootCost S (P ∩ R) z - rootCost S R z) := by
  rw [charge_swap,inter_comm]
  exact charge_left h hR hP hz

theorem charge_gain (S : Finset Site → ℝ) (hP : z ∉ P) (hR : z ∉ R) :
    armGain S P R z = fourPrice S P R z + (rootCost S (P ∩ R) z - rootCost S R z) := by
  have hd : z ∉ P ∩ R := fun hz => hP hz.1
  simp only [fourPrice,armGain,delta,ite_eq_right hP,ite_eq_right hR,ite_eq_right hd,
    ite_eq_right (show z ∉ P ∪ R from not_or.mpr ⟨hP,hR⟩)]
  ring

theorem pay_back (h : StripEntropy S M) (he : ExteriorDecay S)
    (hr : 0 < r) (hm : 0 ≤ m) (hθ : θ-ξ ∈ Ioo 0 π) (w l : ℝ) :
    0 ≤ fourPrice S (back m ξ r) (outgoing m ξ w l r) (capPoint r 0 θ) +
      capDrop S r m (θ-ξ) := by
  have hu := charge_left h (window_back m ξ r) (window_outgoing m ξ w l r)
    (cap_not_back hr hθ m)
  rwa [back_outgoing hm _ _ _ _ hr.le,cap_disk h he hr,back_drop h hr hθ] at hu

theorem pay_front (h : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hr : 0 < r) (hm : 0 ≤ m) (hθ : a-θ ∈ Ioo 0 π)
    (hh : outgoing m ξ w l r ⊆ front m a r)
    {Y : ℝ} (hy : Y ≤ 0 ∨
      (Y = armGain S (back m ξ r) (outgoing m ξ w l r) (capPoint r 0 θ) ∧ θ-ξ ∈ Ioo 0 π)) :
    Y ≤ fourPrice S (back m ξ r) (outgoing m ξ w l r) (capPoint r 0 θ) +
      capDrop S r m (a-θ) := by
  have hz := mt (@hh (capPoint r 0 θ)) (cap_not_front hr hθ m)
  have hp := window_back m ξ r
  have hq := window_outgoing m ξ w l r
  have hd := rootCost_antitone h.submod h.site hq.measurable (window_front m a r).measurable
    hh (capPoint r 0 θ)
  rw [← front_drop h hf hr hθ, ← cap_disk h he hr θ, ← back_outgoing hm ξ w l r hr.le]
  refine le_trans ?_ (add_le_add_right (sub_le_sub_left hd _) _)
  rcases hy with hy | ⟨hy,ht⟩
  · exact hy.trans (charge_right h hp hq hz)
  exact (hy.trans (charge_gain S (cap_not_back hr ht m) hz)).le

theorem four_integrable (h : SiteBound S M) (hP : Window P) (hR : Window R) (r : ℝ) :
    IntegrableOn (fun θ => fourPrice S P R (capPoint r 0 θ)) (Ioo (-π) π) := by
  have hm := ((Moving.const hP).four_measurable (Moving.const hR) S).comp
    (measurable_capPoint (measurable_const (a := r)) (measurable_const (a := 0)) measurable_id')
  exact Integrable.of_bound hm.aestronglyMeasurable (4*M)
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact four_bound h _ _ _)

theorem armGain_integrable (h : SiteBound S M) (hP : Window P) (hR : Window R) (r : ℝ) :
    IntegrableOn (fun θ => armGain S P R (capPoint r 0 θ)) (Ioo (-π) π) := by
  have hi (A : Set ℂ) (ha : Window A) :
      IntegrableOn (fun θ => rootCost S A (capPoint r 0 θ)) (Ioo (-π) π) :=
    Integrable.of_bound (measurable_rootCost S (K := fun _ => A) (measurable_snd ha.measurable)
      (measurable_capPoint measurable_const measurable_const measurable_id')).aestronglyMeasurable M
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact rootCost_bound h _ _)
  exact (hi _ hP).sub' (hi _ (hP.union hR))

end UniqueCFT.Entropy.Sweep.Inner.Far
end
