module

public import UniqueCFT.Geometry.Sector.Corners
public import UniqueCFT.Geometry.RayCut.Boost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Lorentz rescaling of the angular coordinate -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Set

variable {a b c t z : ℝ} {A B C D : Profile}

/-- Angular pullback of a cut by a boost followed by a null rotation. -/
def pull (a z : ℝ) (F : Profile) : Profile := fun y => F (z+a*y)/a

theorem sector_boost (ha : 0 < a) (z b : ℝ) (F : Profile) :
    boost a '' sector (pull a z F) b = sector (fun y => F (z+y)) (a*b) := by
  have hprice (p : Point) (y : ℝ) :
      price (boost a p) (a*y) = a * price p y := by
    simp only [price, boost_depth ha, boost_height ha, zero_mul]
    change (depth 0 p / a)⁻¹ + (a*y-p.2.1/(depth 0 p/a))^2/(a*height 0 p) = _
    rw [div_div_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv, div_eq_mul_inv]
    simp only [mul_inv_rev, inv_inv]
    field_simp
  have hinv (p : Point) : boost a (boost a⁻¹ p) = p := by
    simpa using boost_inv (inv_pos.mpr ha) p
  have ho : IsOpen (boost a '' sector (pull a z F) b) := by
    have he : boost a '' sector (pull a z F) b = boost a⁻¹ ⁻¹' sector (pull a z F) b := by
      ext p
      exact ⟨by rintro ⟨q,hq,rfl⟩; simpa only [mem_preimage, boost_inv ha] using hq,
        fun hp => ⟨_,hp,hinv p⟩⟩
    rw [he]
    exact (isOpen_sector _ _).preimage (continuous_boost _)
  refine Subset.antisymm ?_ ?_
  · rw [sector_eq (fun y => F (z+y))]
    refine interior_maximal ?_ ho
    rintro _ ⟨p,hp,rfl⟩
    simp only [mem_ofPred_eq, boost_depth ha, boost_height ha, zero_mul]
    refine ⟨div_pos (cone_depth hp.1) ha,mul_pos ha (cone_height hp.1),
      mul_lt_mul_of_pos_left hp.2 ha,fun y => ?_⟩
    obtain ⟨u,rfl⟩ : ∃ u, y = a*u := ⟨y/a,(mul_div_cancel₀ _ ha.ne').symm⟩
    rw [hprice]
    exact (div_le_iff₀' ha).mp (cone_le hp.1 _)
  intro p hp
  refine ⟨boost a⁻¹ p,?_,hinv p⟩
  rw [sector_eq]
  refine interior_maximal ?_
    ((isOpen_sector (fun y => F (z+y)) (a*b)).preimage (continuous_boost a)) (a := boost a⁻¹ p)
    (by simpa only [mem_preimage,hinv] using hp)
  intro q hq
  have hd := cone_depth hq.1
  have hh := cone_height hq.1
  have hb : height 0 (boost a q) < a*b := hq.2
  simp only [boost_depth ha, boost_height ha, zero_mul] at hd hh hb
  refine ⟨by simpa only [zero_mul] using (lt_div_iff₀ ha).mp hd, pos_of_mul_pos_right hh ha.le,
    (mul_lt_mul_iff_right₀ ha).mp hb,fun y => ?_⟩
  exact (div_le_iff₀' ha).mpr ((cone_le hq.1 (a*y)).trans_eq (hprice q y))

theorem Corners.pullback (h : Corners c t z A B C D) (ha : 0 < a) (he : a^2*t=c) :
    Corners (a*t) (a*t) 0 (pull a z A) (pull a z B) (pull a z C) (pull a z D) := by
  apply h.map (pull a z)
  · intro F hF
    refine ⟨(hF.continuous.comp (show Continuous (fun y => z+a*y) by fun_prop)).div_const _,
      fun y => (le_div_iff₀ ha).mpr ?_, fun y => (div_le_iff₀ ha).mpr ?_⟩
    · exact le_trans (by rw [← he]; exact le_of_eq (by ring)) (hF.lower _)
    · refine (hF.upper _).trans_eq ?_
      rw [parabola,parabola,← he]
      ring
  · intro F G e y hy
    rw [pull,pull,e _ (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le hy))]
  · intro F G e y hy
    rw [pull,pull,e _ (le_add_of_nonneg_right (mul_nonneg ha.le hy))]

end UniqueCFT.Geometry.Sector
end
