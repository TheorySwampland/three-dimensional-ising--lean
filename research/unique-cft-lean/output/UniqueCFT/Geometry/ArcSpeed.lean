module

public import UniqueCFT.Geometry.ArcChart
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! On the interior of any circular piece the derivative of the graph
is fixed by the circle equation. Its speed times the horizontal line
element is exactly the rotational arm times arc length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real Filter Set
open scoped Topology

structure ArcTrace (g : CapGraph) (p u v : Plane) (s : ℝ) : Prop where
  start : normal (angle u) = u
  finish : normal (angle v) = v
  direction : 0 < s * (angle v - angle u)
  trace : g.Traces (arcSection p u v s)

namespace ArcTrace

variable {g : CapGraph} {p u v : Plane} {s t x : ℝ}

theorem head (h : ArcTrace g p u v s) : arcPath p u v s 0 = p := by
  simp [arcPath, circleArc, arcEnd, arcAngle, h.start]

theorem tail (h : ArcTrace g p u v s) : arcPath p u v s 1 = arcEnd p u v s := by
  simp [arcPath, circleArc, arcAngle, h.finish]

theorem graph (h : ArcTrace g p u v s) : GraphSpan (arcSection p u v s) p (arcEnd p u v s) :=
  arcSection_graph h.start h.finish h.direction

theorem equation (h : ArcTrace g p u v s) (hx : x ∈ Icc p.1 (arcEnd p u v s).1) :
    (g.height x - (p - s • u).2) ^ 2 = s ^ 2 - (x - (p - s • u).1) ^ 2 := by
  rw [← h.graph.extent] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [h.trace _ hz]
  have he := arc_distance hz
  rw [supportCircle, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
    Complex.sq_norm, sq_abs] at he
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, asComplex] at he
  linarith only [he]

theorem height_deriv (h : ArcTrace g p u v s) (hx : x ∈ Ioo p.1 (arcEnd p u v s).1)
    (hn : g.height x ≠ (p - s • u).2) :
    deriv g.height x * (g.height x - (p - s • u).2) = -(x - (p - s • u).1) := by
  have hf := ((hasDerivAt_id' (g.height x)).sub_const (p - s • u).2).pow 2
  have hd := (((hasDerivAt_id' x).sub_const (p - s • u).1).pow 2).const_sub (s ^ 2)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hf hd
  have hu := HasDerivAt.of_comp_left (g.lip.continuous.continuousAt (x := x)) hf hd
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hn))
    (by filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; exact h.equation (Ioo_subset_Icc_self hy))
  rw [hu.deriv]
  have he := sub_ne_zero.mpr hn
  field_simp

theorem interior (h : ArcTrace g p u v s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (arcPath p u v s t).1 ∈ Ioo p.1 (arcEnd p u v s).1 := by
  have hm := arcPath_strictMono (p := p) h.direction
  have hl := hm (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1
  have hr := hm (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) ht.2
  simp only [h.head, h.tail] at hl hr
  exact ⟨hl, hr⟩

theorem cos_pos (h : ArcTrace g p u v s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < cos (arcAngle u v t) := by
  have hu : angle u ∈ Icc (-(π / 2)) (π / 2) := arcsin_mem_Icc _
  have hv : angle v ∈ Icc (-(π / 2)) (π / 2) := arcsin_mem_Icc _
  have hn : angle v ≠ angle u := sub_ne_zero.mp (right_ne_zero_of_mul h.direction.ne')
  apply cos_pos_of_mem_Ioo
  unfold arcAngle
  rcases hn.lt_or_gt with h' | h'
  · constructor <;> nlinarith [hu.2, hv.1, ht.1, ht.2]
  constructor <;> nlinarith [hu.1, hv.2, ht.1, ht.2]

theorem speed (h : ArcTrace g p u v s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    g.speed (arcPath p u v s t).1 * cos (arcAngle u v t) =
      arm (arcPath p u v s t) (normal (arcAngle u v t)) := by
  let z := arcPath p u v s t
  have he : g.height z.1 = z.2 := h.trace _ (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
  have hx : z.1 - (p - s • u).1 = s * sin (arcAngle u v t) := by
    simp [z, arcPath, circleArc, arcEnd, normal]
    ring
  have hy : g.height z.1 - (p - s • u).2 = s * cos (arcAngle u v t) := by
    rw [he]
    simp [z, arcPath, circleArc, arcEnd, normal]
    ring
  have hs := left_ne_zero_of_mul h.direction.ne'
  have hn := hy.symm ▸ mul_ne_zero hs (h.cos_pos ht).ne'
  have hd := h.height_deriv (h.interior ht) (sub_ne_zero.mp hn)
  rw [hy, hx, mul_left_comm, ← mul_neg] at hd
  have ha := mul_left_cancel₀ hs hd
  change (z.1 + deriv g.height z.1 * g.height z.1) * cos (arcAngle u v t) =
    z.1 * cos (arcAngle u v t) + z.2 * -sin (arcAngle u v t)
  rw [he, ← ha]
  ring

end ArcTrace
end UniqueCFT.Geometry
end
