module

public import UniqueCFT.Lattice.Narrow.RelativeCone
public import UniqueCFT.Lattice.Planar.Mixed.Clip
public import UniqueCFT.Geometry.Kelvin.Quadratic
import Mathlib.Tactic.Linarith

/-! A free interface admitting a cone has at most one point on
each short line parallel to the cone axis. The transverse coordinate
is the imaginary part in this frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Narrow Set Metric Geometry.Kelvin Planar
open scoped ComplexConjugate

def lateral (e z : ℂ) : ℝ := (conj e * z).im

variable {e q p z : ℂ} {U V W : Set ℂ} {l κ : ℝ}

theorem lateral_sub (e z w : ℂ) : lateral e (z-w) = lateral e z - lateral e w := by
  rw [lateral,mul_sub,Complex.sub_im]
  rfl

theorem lateral_bound (he : ‖e‖ = 1) (z : ℂ) : |lateral e z| ≤ ‖z‖ := by
  simpa only [lateral,norm_mul,Complex.norm_conj,he,one_mul] using
    Complex.abs_im_le_norm (conj e * z)

theorem axial_bound (he : ‖e‖ = 1) (z : ℂ) : |dot e z| ≤ ‖z‖ := by
  simpa only [he,one_mul] using dot_bound e z

theorem chart_norm (he : ‖e‖ = 1) (z : ℂ) : ‖z‖ ≤ |dot e z| + |lateral e z| := by
  simpa only [dot,lateral,norm_mul,Complex.norm_conj,he,one_mul] using
    Complex.norm_le_abs_re_add_abs_im (conj e * z)

theorem chart_dist (he : ‖e‖ = 1) (q z : ℂ) :
    dist z (q + dot e (z-q) • e) = |lateral e (z-q)| := by
  have hh := InwardCone.across he z q
  simp only [InwardCone.axis,Complex.inv_eq_conj he] at hh
  rw [dot_sub,lateral_sub]
  exact hh

theorem axial_unique (h : PlanePartition U W V) (hu : RelativeCone U W q l κ e)
    (hz : z ∈ closure U ∩ closure V) (hp : p ∈ closure U ∩ closure V)
    (hz' : z ∈ ball q l) (hp' : p ∈ ball q l)
    (he : lateral e (z-q) = lateral e (p-q)) : z = p := by
  have step {x y : ℂ} (hx : x ∈ closure U) (hy : y ∈ closure V)
      (hx' : x ∈ ball q l) (hy' : y ∈ ball q l)
      (he : lateral e (x-q) = lateral e (y-q)) :
      dot e (y-q) ≤ dot e (x-q) := by
    by_contra! hlt
    have hx'' := (axial_bound hu.unit (x-q)).trans_lt
      (show ‖x-q‖ < l from (dist_eq_norm x q) ▸ mem_ball.mp hx')
    have hy'' := (axial_bound hu.unit (y-q)).trans_lt
      (show ‖y-q‖ < l from (dist_eq_norm y q) ▸ mem_ball.mp hy')
    have hd : dot e (y-x) = dot e (y-q) - dot e (x-q) := by
      rw [← dot_sub,sub_sub_sub_cancel_right]
    have ht : dot e (y-x) ∈ Ioo 0 (2*l) :=
      ⟨by rw [hd]; exact sub_pos.mpr hlt,
        by linarith only [hd,(abs_lt.mp hx'').1,(abs_lt.mp hy'').2]⟩
    have h₀ : lateral e (y-x) = 0 := by
      rw [← sub_sub_sub_cancel_right y x q,lateral_sub,he,sub_self]
    have hb := hu.slide x ⟨hx,ball_subset_ball
      (show l ≤ 4*l by linarith [hu.radius]) hx'⟩ _ ht
    have hi : y ∈ interior (closure (U ∪ W)) := by
      apply interior_maximal hb isOpen_ball
      rw [mem_ball,chart_dist hu.unit,h₀,abs_zero]
      exact mul_pos hu.width ht.1
    exact disjoint_left.mp (PlanePartition.away_closure isOpen_interior
      (PlanePartition.fill_disjoint h.right
        (disjoint_union_right.mpr ⟨h.left_right.symm,h.center_right.symm⟩)).symm) hi hy
  have ha := le_antisymm (step hp.1 hz.2 hp' hz' he.symm) (step hz.1 hp.2 hz' hp' he)
  have he' : conj e * (z-q) = conj e * (p-q) := Complex.ext ha he
  have hn : conj e ≠ 0 := norm_ne_zero_iff.mp (by rw [Complex.norm_conj,hu.unit]; exact one_ne_zero)
  exact sub_left_inj.mp (mul_left_cancel₀ hn he')

end UniqueCFT.Entropy.Sweep.Curve
end
