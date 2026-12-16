module

public import UniqueCFT.Geometry.ArcInside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rolling radius for a graph assembled from tangent circular arcs.
The quadratic remainder with respect to either endpoint normal is
stable under concatenation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Set Real

structure ChordEstimate (m : ℝ) (p u q v : Plane) : Prop where
  start : Up u
  finish : Up v
  slope : |q.2-p.2| ≤ q.1-p.1
  change : m*|v.1-u.1| ≤ q.1-p.1
  first : m*|dot u (q-p)| ≤ (q.1-p.1)^2
  last : m*|dot v (q-p)| ≤ (q.1-p.1)^2

variable {m s : ℝ} {p q r u v w : Plane}

namespace ChordEstimate

theorem ordered (h : ChordEstimate m p u q v) : 0 ≤ q.1-p.1 := (abs_nonneg _).trans h.slope

private theorem turn_error (hm : 0 ≤ m) (hu : Up u) (hv : Up v) {x d : ℝ} {y : Plane}
    (he : m*|v.1-u.1| ≤ d) (hy : |y.1| ≤ x) (hy' : |y.2| ≤ x) :
    m*|dot (v-u) y| ≤ 2*d*x := by
  have hx := (abs_nonneg _).trans hy
  have hh := abs_add_le ((v.1-u.1)*y.1) ((v.2-u.2)*y.2)
  rw [abs_mul,abs_mul] at hh
  have h₁ := mul_le_mul_of_nonneg_left hy (abs_nonneg (v.1-u.1))
  have h₂ := mul_le_mul (hv.chord hu) hy' (abs_nonneg _) (abs_nonneg _)
  change m*|(v.1-u.1)*y.1 + (v.2-u.2)*y.2| ≤ _
  linarith only [mul_le_mul_of_nonneg_left (hh.trans (add_le_add h₁ h₂)) hm,
    mul_le_mul_of_nonneg_right he hx]

private theorem total (hm : 0 ≤ m) {A B C d e : ℝ}
    (ha : m*|A| ≤ d^2) (hb : m*|B| ≤ e^2) (hc : m*|C| ≤ 2*d*e) :
    m*|A+B+C| ≤ (d+e)^2 := by
  linarith only [mul_le_mul_of_nonneg_left (abs_add_le (A+B) C) hm,
    mul_le_mul_of_nonneg_left (abs_add_le A B) hm,ha,hb,hc]

theorem join (h : ChordEstimate m p u q v) (k : ChordEstimate m q v r w) (hm : 0 ≤ m) :
    ChordEstimate m p u r w := by
  refine ⟨h.start,k.finish,?_,?_,?_,?_⟩
  · linarith only [abs_sub_le r.2 q.2 p.2,h.slope,k.slope]
  · linarith only [mul_le_mul_of_nonneg_left (abs_sub_le w.1 v.1 u.1) hm,h.change,k.change]
  · have he : dot u (r-p) = dot u (q-p) + dot v (r-q) + dot (u-v) (r-q) := by
      simp only [dot,Prod.fst_sub,Prod.snd_sub]
      ring
    rw [he,show r.1-p.1 = (q.1-p.1)+(r.1-q.1) by ring]
    apply total hm h.first k.first
    exact turn_error hm h.finish h.start (by rw [abs_sub_comm]; exact h.change)
      (abs_of_nonneg k.ordered).le k.slope
  have he : dot w (r-p) = dot v (q-p) + dot w (r-q) + dot (w-v) (q-p) := by
    simp only [dot,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [he,show r.1-p.1 = (q.1-p.1)+(r.1-q.1) by ring]
  apply total hm h.last k.last
  rw [mul_right_comm (2:ℝ)]
  exact turn_error hm k.start k.finish k.change (abs_of_nonneg h.ordered).le h.slope

theorem arc (hu : Up u) (hv : Up v) (hm : m ≤ |s|) (ho : p.1 ≤ q.1)
    (he : q-p = s • (v-u)) : ChordEstimate m p u q v := by
  have hx : q.1-p.1 = s*(v.1-u.1) := congrArg Prod.fst he
  have hy : q.2-p.2 = s*(v.2-u.2) := congrArg Prod.snd he
  have h₁ : |s| * |v.1-u.1| = q.1-p.1 := by
    rw [← abs_mul,← hx,abs_of_nonneg (sub_nonneg.mpr ho)]
  have h₂ : |q.2-p.2| ≤ q.1-p.1 := by
    rw [hy,abs_mul,← h₁]
    exact mul_le_mul_of_nonneg_left (hv.chord hu) (abs_nonneg _)
  have hb : square (q-p) ≤ 2*(q.1-p.1)^2 := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at ha
    simp only [square,dot,Prod.fst_sub,Prod.snd_sub]
    linarith only [ha]
  have hf : 2*s*dot u (q-p) = -square (q-p) := by
    rw [he]
    have ha := congrArg (fun x => s^2*x) (hu.unit.trans hv.unit.symm)
    simp only [square,dot,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at ha ⊢
    linarith only [ha]
  have hl : 2*s*dot v (q-p) = square (q-p) := by
    rw [he]
    have ha := congrArg (fun x => s^2*x) (hu.unit.trans hv.unit.symm)
    simp only [square,dot,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at ha ⊢
    linarith only [ha]
  have ht (x : ℝ) (h : |2*s*x| = square (q-p)) : m*|x| ≤ (q.1-p.1)^2 := by
    rw [abs_mul,abs_mul,abs_of_pos two_pos] at h
    linarith only [h,hb,mul_le_mul_of_nonneg_right hm (abs_nonneg x)]
  exact ⟨hu,hv,h₂,(mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans_eq h₁,
    ht _ (by rw [hf,abs_neg,abs_of_nonneg (square_nonneg _)]),
    ht _ (by rw [hl,abs_of_nonneg (square_nonneg _)])⟩

end ChordEstimate
end UniqueCFT.Geometry.FourArc
end
