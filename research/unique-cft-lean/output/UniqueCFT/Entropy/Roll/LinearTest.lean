module

public import UniqueCFT.Entropy.Roll.LinearScale
public import UniqueCFT.Entropy.Roll.LinearSample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same first variation inequality controls a central truncation
and a tilted collar. The geometry enters only via the observed history,
the angular sector and a speed comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real MeasureTheory Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon
open UniqueCFT.Entropy.Sweep.Roll.Guard ArcLoop

variable {R r κ h s η y N M a L B ψ c : ℝ} {A W : Set ℂ}
  {S : Finset Site → ℝ} {f : ℝ → ℝ}

private theorem cap_density (hs : StripEntropy S M) (hn : 0 < N)
    (g : Gap (N*R+N*r) (N*r)) (hp : ψ ∈ Icc 0 (π/2)) {φ : ℝ}
    (hu : f φ ∈ Icc 0 π) (hv : c*sin φ ≤ sin (a+φ)-κ)
    (hr : rootCost S A (capPoint (N*r) 0 (a+φ)) = angular S (N*R+N*r) (N*r) ψ (f φ)) :
    c/N*capSample S N R r f ψ φ ≤ N*r*(sin (a+φ)-κ) *
      (rootMean S (N*r)-rootCost S A (capPoint (N*r) 0 (a+φ))) := by
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv g.pos.le)
    (g.deficit hs.submod hs.site hp hu).1
  rw [hr,capSample]
  refine le_trans (le_of_eq ?_) hh
  field_simp

namespace Run

variable (g : Run r κ h)
include g

theorem cap_test (hs : StripEntropy S M) (hn : 0 < N) (hg : r ≤ 2*R)
    (hp : ψ ∈ Icc 0 (π/2)) (ht : s ∈ Ioo 0 h) (hη : 0 < η) (hy : 4*h ≤ y*r)
    (hw : Window W) (hd : Disjoint (swept (N*r) κ (N*h) \ closedBall 0 (N*r)) W)
    (ha : MeasurableSet A) (hi : ∀ z ∈ A, z+((N*s:ℝ):ℂ) ∈ swept (N*r) κ (N*s) ∪ W)
    (hf : Measurable f) (hL : L ≤ B)
    (hu : ∀ φ ∈ Ioc L B, f φ ∈ Icc 0 π)
    (hT : ∀ φ ∈ Ioc L B, a+φ ∈ sector κ η)
    (hv : ∀ φ ∈ Ioc L B, c*sin φ ≤ sin (a+φ)-κ)
    (hr : ∀ φ ∈ Ioc L B, rootCost S A (capPoint (N*live r κ s) 0 (a+φ)) =
      angular S (N*R+N*r) (N*live r κ s) ψ (f φ)) :
    c*(∫ φ in Ioc L B, capSample S N (R+κ*s) (live r κ s) f ψ φ) ≤
      N*price S (N*r) κ W η (N*s) + π*(N^2*live r κ s*remoteLoss S y η (N*live r κ s)) := by
  have hx (θ : ℝ) (hθ : θ ∈ Ioc (a+L) (a+B)) : θ-a ∈ Ioc L B :=
    ⟨by linarith only [hθ.1],by linarith only [hθ.2]⟩
  have hs' : Ioc (a+L) (a+B) ⊆ sector κ η := by
    intro θ hθ
    simpa only [add_sub_cancel] using hT _ (hx θ hθ)
  have hj := translated_integrable hs hf N (R+κ*s) (live r κ s) ψ a L B (c/N)
  have he := (g.scale hn).slice hs (scale_time hn ht) (scale_thin hn hy) hη hw hd ha hi
    measurableSet_Ioc hs' hj
  have hb : (∫ θ in Ioc (a+L) (a+B), c/N*capSample S N (R+κ*s) (live r κ s) f ψ (θ-a)) ≤
      price S (N*r) κ W η (N*s) +
        π*(live (N*r) κ (N*s)*remoteLoss S y η (live (N*r) κ (N*s))) := by
    apply he
    intro θ hθ
    have hk := hx θ hθ
    have hq : N*(R+κ*s)+N*live r κ s = N*R+N*r := by unfold live; ring
    have hp' : Gap (N*(R+κ*s)+N*live r κ s) (N*live r κ s) :=
      hq.symm ▸ g.scaled_gap hn hg (Ioo_subset_Icc_self ht)
    have hr' := hr (θ-a) hk
    rw [← hq] at hr'
    have hh := cap_density hs hn hp' hp (hu _ hk) (hv _ hk) hr'
    rw [add_sub_cancel] at hh
    rw [scale_live]
    exact hh
  rw [translated_integral hL,scale_live] at hb
  have hm := mul_le_mul_of_nonneg_left hb hn.le
  rw [← mul_assoc,mul_div_cancel₀ _ hn.ne'] at hm
  exact hm.trans_eq (by ring)

end Run
end UniqueCFT.Geometry.Roll.Linear
end
