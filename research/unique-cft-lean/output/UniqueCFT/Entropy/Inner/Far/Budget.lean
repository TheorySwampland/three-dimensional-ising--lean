module

public import UniqueCFT.Entropy.Inner.Far.Layer
public import UniqueCFT.Entropy.TubeExcess
import Mathlib.Tactic.Linarith

/-! The endpoint information of the clipped pair is no larger than
the contact of the entire straight arms in their common frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set MeasureTheory Metric

variable {S : Finset Site → ℝ} {M m t s : ℝ}

theorem meanGap_extend {P R R' : Set ℂ} (h : Submodular S)
    (hP : Window P) (hR : Window R) (hR' : Window R') (hu : R ⊆ R')
    (hi : P ∩ R = P ∩ R') :
    meanGap S P R ≤ meanGap S P R' := by
  have ht := average_submodular h (hP.union hR) hR'
  rw [union_inter_distrib_right,inter_eq_left.mpr hu,← hi,union_eq_right.mpr inter_subset_right,
    union_assoc,union_eq_right.mpr hu] at ht
  rw [meanGap,meanGap,hi]
  linarith only [ht]

theorem full_arm (h : StripEntropy S M) (hm : 0 ≤ m) (ht : 0 ≤ t) (ξ : ℝ) :
    meanGap S (back m ξ t) (front m ξ t) = contact S t (m*t) (m*t) := by
  have hu := mul_nonneg hm ht
  have hp := window_tube t (-(m*t)) 0
  have hr := window_tube t 0 (m*t)
  have ha := window_back m ξ t
  have hb := window_front m ξ t
  rw [meanGap,average_rotate S hp ha (Circle.exp ξ) (fun _ => Iff.rfl),
    average_rotate S hr hb (Circle.exp ξ) (fun _ => Iff.rfl),
    average_rotate S (hp.inter hr) (ha.inter hb) (Circle.exp ξ) (fun _ => Iff.rfl),
    average_rotate S (hp.union hr) (ha.union hb) (Circle.exp ξ) (fun _ => Iff.rfl),
    tube_inter (neg_nonpos.mpr hu) hu, tube_union (neg_nonpos.mpr hu) le_rfl hu,
    average_tube_eq_cost h.translate t (-(m*t)) 0, average_tube_eq_cost h.translate t (-(m*t)) (m*t),
    sub_neg_eq_add,sub_neg_eq_add,zero_add,contact_eq_cost h.translate _ hu hu,← cost_zero]
  rfl

theorem arm_budget (h : StripEntropy S M) (hs : 0 < s) (ht : s ≤ t)
    (hm : 0 ≤ m) (ξ w l : ℝ) :
    (∫ z in layer s t, fourPrice S (back m ξ ‖z‖) (outgoing m ξ w l ‖z‖) z) ≤
      excess S t (m*t) := by
  have ht' := hs.le.trans ht
  have hu := mul_nonneg hm ht'
  have he : back m ξ t ∩ outgoing m ξ w l t = back m ξ t ∩ front m ξ t := by
    rw [back_outgoing hm ξ w l t ht', back, front, ← preimage_inter,
      tube_inter (neg_nonpos.mpr hu) hu, tube_singleton,Complex.ofReal_zero]
    ext z
    simp only [mem_preimage,mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map]
  exact (layer_price h hs ht hm ξ w l).trans ((meanGap_extend h.submod (window_back _ _ _)
    (window_outgoing _ _ _ _ _) (window_front _ _ _) (fun _ hz => hz.1.1) he).trans
    ((full_arm h hm ht' ξ).trans_le (contact_le_excess h.submod h.translate h.nonneg _ hu hu)))

end UniqueCFT.Entropy.Sweep.Inner.Far
end
