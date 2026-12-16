module

public import UniqueCFT.Entropy.Loop.Corner.Profile
public import UniqueCFT.Entropy.Loop.Corner.Line
public import UniqueCFT.Entropy.Loop.Corner.LowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Center the strip at the junction of its two linear pieces. The
recentered domain lies inside a fixed sharp corner, with exact
agreement throughout an expanding band of heights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real Filter TwoSided Inner.Polygon
open scoped Topology

variable {s β T x : ℝ} {z : ℂ} {S : Finset Site → ℝ} {M : ℝ}

def pivot (s β T : ℝ) : ℂ := ⟨-abscissa s β T,-T⟩

def middle (s β T : ℝ) := {z : ℂ | z + pivot s β T ∈ front (2*T) (cap s β T)}

theorem measurable_middle (s β T : ℝ) : MeasurableSet (middle s β T) :=
  (measurable_front _ (measurable_cap s β T)).preimage (measurable_id.add measurable_const)

theorem middle_iff (s β T : ℝ) (z : ℂ) :
    z ∈ middle s β T ↔ T-z.im ∈ Ioo 0 (2*T) ∧
      abscissa s β T - abscissa s β (min (T-z.im) T) < z.re := by
  simp only [middle,front,cap,pivot,mem_ofPred_eq,Complex.add_im,Complex.add_re,
    show -(z.im + -T) = T-z.im by ring]
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith

theorem middle_elbow (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (hT : 2*s < T) :
    middle s β T ⊆ elbow β := by
  intro z hz
  obtain ⟨hy,hx⟩ := (middle_iff s β T z).mp hz
  have hp := acute_sine hb
  have hk : 0 < min (T-z.im) T :=
    lt_min hy.1 ((mul_nonneg zero_le_two hs).trans_lt hT)
  have hl := shoulder_below hb hs hT hk (min_le_right _ _)
  have hu := shoulder_le hb s hk
  have hh := mul_le_mul_of_nonneg_left (min_le_left (T-z.im) T) (acute_cosine hb).le
  refine ⟨(sub_nonneg.mpr hl).trans_lt hx,?_⟩
  linarith only [hu,hh,shoulder_eq hb hs hT,mul_lt_mul_of_pos_left hx hp]

theorem elbow_middle (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (hT : 2*s < T)
    (hlo : -T < z.im) (hhi : z.im < T-2*s) (hz : z ∈ elbow β) :
    z ∈ middle s β T := by
  rw [middle_iff]
  refine ⟨⟨by linarith only [hhi,hs],by linarith only [hlo]⟩,?_⟩
  rcases le_total z.im 0 with h|h
  · rw [min_eq_right (by linarith only [h]),sub_self]
    exact hz.1
  rw [min_eq_left (by linarith only [h])]
  apply lt_of_mul_lt_mul_left _ (acute_sine hb).le
  rw [mul_sub,shoulder_eq hb hs hT,shoulder_eq hb hs (by linarith only [hhi])]
  linarith only [hz.2]

theorem middle_limit (hh : Submodular S) (hm : SiteBound S M)
    (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (z : ℂ) :
    Tendsto (fun T => rootCost S (middle s β T) z) atTop
      (𝓝 (rootCost S (elbow β) z)) := by
  apply tendsto_inside hh hm (measurable_middle s β)
    ((eventually_gt_atTop (2*s)).mono fun _ ht => middle_elbow hs hb ht)
  intro w hw
  filter_upwards [eventually_gt_atTop (2*s),eventually_gt_atTop (-w.im),
    eventually_gt_atTop (w.im+2*s)] with T ht hu hv
  exact elbow_middle hs hb ht (by linarith only [hu]) (by linarith only [hv]) hw

def rayPoint (β : ℝ) (j : Bool) (x : ℝ) : ℂ :=
  if j then Complex.mk (x/sin β*cos β) x else Complex.mk 0 (-x)

def level (j : Bool) (T x : ℝ) := if j then T-x else T+x

theorem reading_middle (S : Finset Site → ℝ)
    (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (hT : 2*s < T)
    (hx : 0 < x) (hx' : x < T-2*s) (j : Bool) :
    reading S s β T (level j T x) = rootCost S (middle s β T) (rayPoint β j x) := by
  have he : rootCost S (front (2*T) (cap s β T)) (rayPoint β j x + pivot s β T) =
      rootCost S (middle s β T) (rayPoint β j x) := by
    simpa only [rotation_apply,Circle.coe_one,one_mul] using
      rootCost_motion (A := middle s β T) (B := front (2*T) (cap s β T))
        S 1 (pivot s β T) (fun w => by simp only [rotation_apply,Circle.coe_one,one_mul]; rfl)
        (rayPoint β j x)
  rw [← he,reading]
  congr 1
  cases j
  · apply Complex.ext <;> simp only [pivot,rayPoint,level,cap,Bool.false_eq_true,↓reduceIte,
      Complex.add_re,Complex.add_im,min_eq_right (le_add_of_nonneg_right hx.le)] <;> ring
  · have hf := shoulder_diff hb hs hT (show 2*s < T-x by linarith only [hx'])
    rw [sub_sub_cancel] at hf
    apply Complex.ext <;> simp only [pivot,rayPoint,level,cap,↓reduceIte,Complex.add_re,
      Complex.add_im,min_eq_left (sub_le_self T hx.le)] <;> linarith only [hf]

theorem middle_reading_limit (hh : Submodular S) (hm : SiteBound S M)
    (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (j : Bool) (hx : 0 < x) :
    Tendsto (fun T => reading S s β T (level j T x)) atTop
      (𝓝 (rootCost S (elbow β) (rayPoint β j x))) := by
  refine (middle_limit hh hm hs hb _).congr' ?_
  filter_upwards [eventually_gt_atTop (2*s),eventually_gt_atTop (x+2*s)] with T ht hu
  exact (reading_middle S hs hb ht hx (by linarith only [hu]) j).symm

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
