module

public import UniqueCFT.Lattice.Loop.ContactUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An angular neighborhood of the normal cut sees the entire annulus.
On the opposite ray it sees no point of a step sweep. Both assertions
use radial projection in the rotating frame and include a fixed angular
margin.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Set Metric UniqueCFT.Geometry

variable {d r m u a b : ℝ} {z : ℂ}

theorem side_add (z : ℂ) (m u : ℝ) :
    side (m+u) z = side m z * cos u + projection z m * sin u := by
  simp only [side_eq,projection,cos_add,sin_add]
  ring

theorem projection_add (z : ℂ) (m u : ℝ) :
    projection z (m+u) = projection z m * cos u - side m z * sin u := by
  simp only [side_eq,projection,cos_add,sin_add]
  ring

theorem side_square (z : ℂ) (m : ℝ) :
    side m z ^ 2 + projection z m ^ 2 = ‖z‖ ^ 2 := by
  rw [← (rotation (normalFrame m)).norm_map z,Complex.sq_norm,Complex.normSq_apply,radial_eq]
  simp only [side,sq]

theorem width_sin_pos : 0 < sin angleWidth :=
  sin_pos_of_pos_of_lt_pi angleWidth_pos (by unfold angleWidth; linarith [pi_pos])

theorem close_axis (hz : |side m z| < sin angleWidth * projection z m) :
    ∃ t ∈ Icc (m-angleWidth) (m+angleWidth), side t z = 0 ∧ 0 < projection z t := by
  have hh := angleWidth_pos
  have hp := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hz) width_sin_pos.le
  have hb : |side m z * cos angleWidth| < projection z m * sin angleWidth := by
    rw [abs_mul,mul_comm (projection z m)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_lt hz
  have hc : Continuous (fun t => side t z) := by
    simp only [side_eq]
    fun_prop
  have hl : side (m-angleWidth) z ≤ 0 := by
    rw [sub_eq_add_neg,side_add,sin_neg,cos_neg]
    linarith only [(abs_lt.mp hb).2]
  have hu : 0 ≤ side (m+angleWidth) z := by
    rw [side_add]
    linarith only [(abs_lt.mp hb).1]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc
    (by linarith only [hh] : m-angleWidth ≤ m+angleWidth) hc.continuousOn ⟨hl,hu⟩
  refine ⟨t,ht,he,?_⟩
  change side t z = 0 at he
  have hv := projection_add z t (m-t)
  rw [add_sub_cancel,he,zero_mul,sub_zero] at hv
  rw [hv] at hp
  apply pos_of_mul_pos_left hp
  unfold angleWidth at ht
  exact cos_nonneg_of_mem_Icc ⟨by linarith only [ht.2,pi_pos],by linarith only [ht.1,pi_pos]⟩

theorem Gap.annular (h : Gap d r) (hz : z ∈ region d r a b) :
    ‖z‖ ∈ Ioo (d-r) (d+r) := by
  obtain ⟨θ,_,ht⟩ := mem.mp hz
  have h₁ := dist_triangle z (orbit d θ) 0
  have h₂ := dist_triangle_left (orbit d θ) 0 z
  simp only [dist_zero_right,orbit_norm h.large] at h₁ h₂
  exact ⟨by linarith only [ht,h₂,dist_comm z (orbit d θ)],
    by linarith only [ht,h₁]⟩

theorem Gap.axis_mem (h : Gap d r) (hz : |side m z| < sin angleWidth * projection z m)
    (hn : ‖z‖ ∈ Ioo (d-r) (d+r)) :
    z ∈ region d r (m-angleWidth) (m+angleWidth) := by
  obtain ⟨t,ht,he,hp⟩ := close_axis hz
  have hs := side_square z t
  rw [he,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hs
  have hv := (sq_eq_sq₀ hp.le (norm_nonneg _)).mp hs
  refine mem.mpr ⟨t,ht,?_⟩
  rw [← sq_lt_sq₀ dist_nonneg h.pos.le,distance_sq,hv]
  have hx : |‖z‖-d| < r :=
    abs_lt.mpr ⟨by linarith only [hn.1],by linarith only [hn.2]⟩
  linarith only [sq_lt_sq.mpr (hx.trans_eq (abs_of_pos h.pos).symm)]

theorem Gap.axis_positive (h : Gap d r) (hz : side m z = 0)
    (hu : |u| ≤ 6*angleWidth) (hw : dist z (orbit d (m+u)) < r) :
    0 < projection z m := by
  have he := reflection m u d z
  rw [hz,mul_zero,sub_eq_zero,sq_eq_sq₀ dist_nonneg dist_nonneg] at he
  have hx := he ▸ hw
  have hl := (abs_le.mp hu).1
  have hr := (abs_le.mp hu).2
  unfold angleWidth at hr hl
  have h₁ := h.close (by linarith only [hr]) hx hw
  have h₂ := h.close (by linarith only [hl]) hw hx
  have ht : 0 < projection z (m+u) :=
    pos_of_mul_pos_right (lt_trans
      (by linarith only [sq_nonneg ‖z‖,sq_nonneg r,h.spaced]) (h.near_iff.mp hw))
        (mul_pos two_pos h.large).le
  rw [projection_add,hz,zero_mul,sub_zero] at ht
  exact pos_of_mul_pos_left ht
    (cos_nonneg_of_mem_Icc ⟨by linarith only [h₂,pi_pos],by linarith only [h₁,pi_pos]⟩)

theorem Gap.opposite_miss (h : Gap d r)
    (hz : |side m z| < sin angleWidth * (-projection z m)) :
    z ∉ region d r (m-5*angleWidth) (m+5*angleWidth) := by
  have hs (t : ℝ) : side t (-z) = -side t z := by
    simp only [side_eq,Complex.neg_re,Complex.neg_im]
    ring
  have hp (t : ℝ) : projection (-z) t = -projection z t := by
    simp only [projection,Complex.neg_re,Complex.neg_im]
    ring
  have hi : |side m (-z)| < sin angleWidth * projection (-z) m := by
    rwa [hs,hp,abs_neg]
  obtain ⟨t,ht,ht',hv⟩ := close_axis hi
  rw [hs,neg_eq_zero] at ht'
  rw [hp,neg_pos] at hv
  intro he
  obtain ⟨u,hu,hw⟩ := mem.mp he
  have h₁ : |u-t| ≤ 6*angleWidth := abs_le.mpr
    ⟨by linarith only [ht.2,hu.1],by linarith only [ht.1,hu.2]⟩
  exact hv.not_ge (h.axis_positive ht' h₁ (by rwa [add_sub_cancel])).le

end UniqueCFT.Entropy.Sweep.ArcLoop
end
