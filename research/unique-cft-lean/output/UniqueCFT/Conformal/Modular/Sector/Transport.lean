module

public import UniqueCFT.Conformal.Modular.Sector.Exhaustion
public import UniqueCFT.Conformal.Modular.Sector.Shift
public import UniqueCFT.Geometry.Sector.Boost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Transport of modular identities to arbitrary quadratic reference disks -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector Geometry.RayCut UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {A B C D : Profile} {a b c t z r : ℝ}

theorem sector_shift_image (z b : ℝ) (F : Profile) :
    weylMove 0 z '' sector F b = sector (fun y => F (y-z)) b := by
  have hh (p : Point) (hp : p ∈ cone F) : height 0 (weylMove 0 z p) = height 0 p := by
    have hn : 0 < -p.1 := by simpa [depth] using cone_depth hp
    have hn₁ : p.1 ≠ 0 := (neg_pos.mp hn).ne
    simp only [height, weylMove, nullMove, depth, zero_sub]
    field_simp
    ring
  unfold sector
  rw [← cone_shift_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp.1,rfl⟩,(hh _ hp.1).trans_lt hp.2⟩
  rintro _ ⟨⟨p,hp,rfl⟩,hh'⟩
  exact ⟨p,⟨hp,(hh _ hp).symm.trans_lt hh'⟩,rfl⟩

theorem Identity.transport {k : ℝ} {T : Profile → Profile}
    (h : Identity G k (T A) (T B) (T C) (T D) r)
    (u : Motion H) (hu : u G.vacuum = G.vacuum) (hr : 0 < r)
    (he : ∀ F, conjugate u (G.net.alg (sector (T F) k)) = G.net.alg (sector F b)) :
    Identity G b A B C D r := by
  have e (F : Profile) : boostAt G.vacuum (G.net.alg (sector F b)) r =
      u * boostAt G.vacuum (G.net.alg (sector (T F) k)) r * u⁻¹ := by
    rw [← he F]
    exact (canonical G.vacuum).covariant _ _ hu _ hr
  unfold Identity
  rw [e A,e B,e C,e D]
  unfold Identity at h
  simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
    congrArg (fun x => u * x * u⁻¹) h

theorem of_centered (K : Kinematics G) (hc : 0 < c) (ht : 0 < t)
    (h : Corners c t z A B C D) (hr : 0 < r)
    (centered : ∀ {d : ℝ} {P Q R S}, 0 < d → Corners d d 0 P Q R S →
      Identity G d⁻¹ P Q R S r) : Identity G t⁻¹ A B C D r := by
  let a := Real.sqrt (c/t)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hc ht)
  have he : a^2*t=c := by
    rw [show a^2 = c/t from Real.sq_sqrt (div_pos hc ht).le, div_mul_cancel₀ _ ht.ne']
  have hk := centered (mul_pos ha ht) (h.pullback ha he)
  refine hk.transport (K.weyl.op 0 z * boostAt G.vacuum (G.net.cut 0) a) ?_ hr ?_
  · change K.weyl.op 0 z (boostAt G.vacuum (G.net.cut 0) a G.vacuum) = _
    rw [boostAt_eq G.base, unitary_vacuum, K.vacuum_weyl]
  intro F
  rw [conjugate_mul,K.boost_image _ ha _ (isOpen_sector _ _),sector_boost ha,
    K.weyl_image _ _ _ (isOpen_sector _ _),sector_shift_image]
  simp only [add_sub_cancel]
  congr 2
  field_simp

end UniqueCFT.Modular.Sector
end
