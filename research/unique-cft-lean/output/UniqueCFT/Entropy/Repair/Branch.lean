module

public import UniqueCFT.Entropy.Repair.Frame
public import UniqueCFT.Entropy.Loop.Splice.Trap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! Circular graph pieces in local signed coordinates. Equality of
the graph on the prescribed arc and the global unit Lipschitz estimate
give the full local membership test away from ties. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.CapGraph Real Set Metric Sweep.Anchor

def tip (r φ : ℝ) : ℂ := ⟨-(r*sin φ),-(r*(1-cos φ))⟩

structure Branch (G : CapGraph) (N : ℝ) (p : Plane) (θ s δ β : ℝ) : Prop where
  scale : 0 < N
  signed : s ≠ 0
  direction : δ = -1 ∨ δ = 1
  angle : |θ| ≤ 1/4
  mark : |(N • p).1| ≤ G.T/4
  high : G.T/2 ≤ (N • p).2
  edge : ∀ φ ∈ Icc 0 β,
    G.height (frame N p θ s δ (tip (N*|s|) φ)).re = (frame N p θ s δ (tip (N*|s|) φ)).im

variable {G : CapGraph} {s N θ δ β r φ : ℝ} {p : Plane} {z w : ℂ}

theorem face_norm (hs : s ≠ 0) (hd : δ = -1 ∨ δ = 1) (z : ℂ) :
    ‖face s δ z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply]
  rcases hs.lt_or_gt with hs|hs <;> rcases hd with rfl|rfl <;>
    simp [face,sign_of_pos,sign_of_neg,hs]

theorem frame_dist (hs : s ≠ 0) (hd : δ = -1 ∨ δ = 1) (N θ : ℝ) (p : Plane) (z w : ℂ) :
    dist (frame N p θ s δ z) (frame N p θ s δ w) = dist z w := by
  have he : face s δ z - face s δ w = face s δ (z-w) := by
    apply Complex.ext <;> simp [face,mul_sub]
  rw [frame,frame,dist_add_right]
  change dist (rotation (Circle.exp (-θ)) (face s δ z)) (rotation (Circle.exp (-θ)) (face s δ w)) = _
  rw [LinearIsometryEquiv.dist_map,dist_eq_norm,he,face_norm hs hd,← dist_eq_norm]

theorem tip_sphere (hr : 0 < r) (φ : ℝ) : dist (tip r φ) (pole r) = r := by
  rw [← sq_eq_sq₀ dist_nonneg hr.le,← sub_eq_zero,pole_dist]
  simp only [tip]
  linarith only [congrArg (fun u => r^2*u) (sin_sq_add_cos_sq φ)]

private theorem choose_tip (_hr : 0 < r) (hb : β ∈ Ioc 0 (1/2)) (hx : z.re ≤ 0)
    (hu : -z.re ≤ r*sin β) : ∃ φ ∈ Icc 0 β, z.re = (tip r φ).re := by
  have hc : Continuous (fun φ : ℝ => r*sin φ) := by fun_prop
  obtain ⟨φ,hφ,he⟩ := intermediate_value_Icc hb.1.le hc.continuousOn
    (show -z.re ∈ Icc (r*sin 0) (r*sin β) by rw [sin_zero,mul_zero]; exact ⟨neg_nonneg.mpr hx,hu⟩)
  exact ⟨φ,hφ,by simp only [tip]; linarith only [he]⟩

theorem tip_order (hr : 0 < r) (hφ : φ ∈ Icc 0 (1/2))
    (hx : z.re = (tip r φ).re) (hy : -r < z.im) :
    dist z (pole r) < r ↔ z.im < (tip r φ).im := by
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo
    ⟨by linarith only [hφ.1,two_le_pi],by linarith only [hφ.2,two_le_pi]⟩
  have hp : 0 < (tip r φ).im+r := by simp only [tip]; linarith only [mul_pos hr hc]
  rw [← sq_lt_sq₀ dist_nonneg hr.le]
  have he : dist z (pole r)^2 = r^2 + (z.im+r)^2 - ((tip r φ).im+r)^2 := by
    have hu := pole_dist z r
    rw [hx] at hu
    have hv := pole_dist (tip r φ) r
    rw [tip_sphere hr] at hv
    linarith only [hu,hv]
  rw [he,sub_lt_iff_lt_add,add_lt_add_iff_left,sq_lt_sq₀ (by linarith only [hy]) hp.le,
    add_lt_add_iff_right]

private theorem graph_cmp (G : CapGraph) (hw : G.height w.re = w.im)
    (hz : z ∈ G.strip) (h : |z.re-w.re| < |z.im-w.im|) :
    z ∈ G.body ↔ z.im < w.im := by
  rw [G.on_strip hz]
  have he := (G.change z.re w.re).trans_lt h
  rw [hw] at he
  rcases le_or_gt z.im w.im with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at he
    exact iff_of_true (by linarith only [(abs_lt.mp he).1])
      (by linarith only [he,abs_nonneg (G.height z.re-w.im)])
  rw [abs_of_pos (sub_pos.mpr hh)] at he
  exact iff_of_false (by linarith only [(abs_lt.mp he).2]) hh.not_gt

namespace Branch
variable (g : Branch G N p θ s δ β)
include g

theorem strip_wide (hz : ‖z‖ < G.T/4) : frame N p θ s δ z ∈ G.strip := by
  have ht : ‖turn θ (face s δ z)‖ < G.T/4 := by rw [turn_norm,face_norm g.signed g.direction]; exact hz
  unfold frame
  constructor
  · rw [Complex.add_re]
    exact (abs_add_le _ _).trans_lt (by
      change _ + |(N • p).1| < _
      linarith only [g.mark,G.pos,(Complex.abs_re_le_norm _).trans_lt ht])
  rw [Complex.add_im]
  change 0 < _ + (N • p).2
  linarith only [g.high,G.pos,(abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt ht)).1]

theorem order_wide (hx : z.re = (tip (N*|s|) φ).re) (hz : ‖z‖ < G.T/4)
    (he : z.im ≠ (tip (N*|s|) φ).im) (hφ : φ ∈ Icc 0 β) :
    z ∈ localSide G.body N p θ s δ ↔ z.im < (tip (N*|s|) φ).im := by
  let w := tip (N*|s|) φ
  have hp : |sin θ| < cos θ := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) g.angle 2
    rw [sq_abs] at hh
    linarith only [abs_sin_le_abs (x := θ),g.angle,one_sub_sq_div_two_le_cos (x := θ),hh]
  have h₁ : (frame N p θ s δ z).re - (frame N p θ s δ w).re =
      sin θ * (sign s * (z.im-w.im)) := by
    simp only [frame,Complex.add_re,turn_re,face,hx,w]
    ring
  have h₂ : (frame N p θ s δ z).im - (frame N p θ s δ w).im =
      cos θ * (sign s * (z.im-w.im)) := by
    simp only [frame,Complex.add_im,turn_im,face,hx,w]
    ring
  have hc := (abs_nonneg _).trans_lt hp
  have hn : sign s * (z.im-w.im) ≠ 0 := by
    refine mul_ne_zero ?_ (sub_ne_zero.mpr he)
    rcases g.signed.lt_or_gt with h|h <;> simp [sign_of_neg,sign_of_pos,h]
  have hm := graph_cmp G (g.edge φ hφ) (g.strip_wide hz) (by
    rw [h₁,h₂,abs_mul,abs_mul (cos θ),abs_of_pos hc]
    exact mul_lt_mul_of_pos_right hp (abs_pos.mpr hn))
  have hd (x : ℝ) : cos θ*x < 0 ↔ x < 0 := by
    rw [← mul_zero (cos θ),mul_lt_mul_iff_right₀ hc,mul_zero]
  rw [← sub_neg,h₂,hd] at hm
  rw [localSide,mem_preimage,side]
  rcases g.signed.lt_or_gt with h|h
  · rw [ite_eq_right h.not_gt,mem_compl_iff,hm,sign_of_neg h,neg_one_mul,neg_lt_zero,
      sub_pos,not_lt]
    exact ⟨fun hle => hle.lt_of_ne he,le_of_lt⟩
  rw [ite_eq_left h,hm,sign_of_pos h,one_mul,sub_neg]

theorem mem_wide (hb : β ∈ Ioc 0 (1/2)) (hx : z.re ≤ 0)
    (hu : -z.re ≤ N*|s| * sin β) (hy : -(N*|s|) < z.im) (hz : ‖z‖ < G.T/4)
    (hn : 0 < s ∨ dist z (pole (N*|s|)) ≠ N*|s|) :
    z ∈ localSide G.body N p θ s δ ↔ dist z (pole (N*|s|)) < N*|s| := by
  have hr := mul_pos g.scale (abs_pos.mpr g.signed)
  obtain ⟨φ,hφ,hx'⟩ := choose_tip hr hb hx hu
  by_cases he : z.im = (tip (N*|s|) φ).im
  · have hv : z = tip (N*|s|) φ := Complex.ext hx' he
    have hs := hn.resolve_right fun hn' => hn' (hv ▸ tip_sphere hr φ)
    rw [localSide,mem_preimage,side,ite_eq_left hs,G.on_strip (g.strip_wide hz),hv,g.edge φ hφ,
      tip_sphere hr]
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  rw [g.order_wide hx' hz he hφ,tip_order hr ⟨hφ.1,hφ.2.trans hb.2⟩ hx' hy]


theorem strip (hz : ‖z‖ ≤ G.T/8) : frame N p θ s δ z ∈ G.strip :=
  g.strip_wide (by linarith only [hz,G.pos])

theorem order (hx : z.re = (tip (N*|s|) φ).re) (hz : ‖z‖ ≤ G.T/8)
    (he : z.im ≠ (tip (N*|s|) φ).im) (hφ : φ ∈ Icc 0 β) :
    z ∈ localSide G.body N p θ s δ ↔ z.im < (tip (N*|s|) φ).im :=
  g.order_wide hx (by linarith only [hz,G.pos]) he hφ

theorem mem (hb : β ∈ Ioc 0 (1/2)) (hx : z.re ≤ 0)
    (hu : -z.re ≤ N*|s| * sin β) (hy : -(N*|s|) < z.im) (hz : ‖z‖ ≤ G.T/8)
    (hn : 0 < s ∨ dist z (pole (N*|s|)) ≠ N*|s|) :
    z ∈ localSide G.body N p θ s δ ↔ dist z (pole (N*|s|)) < N*|s| :=
  g.mem_wide hb hx hu hy (by linarith only [hz,G.pos]) hn

end Branch
end UniqueCFT.Entropy.Repair
end
