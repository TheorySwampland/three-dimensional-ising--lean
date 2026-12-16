module

public import UniqueCFT.Geometry.Wedge.Cone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Boost covariance of a null cut, before passing to an operator net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set

def boost (r : ℝ) (p : Point) : Point := (p.1/r, p.2.1, r*p.2.2)

theorem continuous_boost (r : ℝ) : Continuous (boost r) :=
  (continuous_fst.div_const _).prodMk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_const.mul (continuous_snd.comp continuous_snd)))

theorem boost_mul (r s : ℝ) (p : Point) : boost r (boost s p) = boost (r*s) p := by
  simp only [boost, div_eq_mul_inv, mul_inv_rev]
  apply Prod.ext
  · dsimp; ring
  · apply Prod.ext
    · rfl
    · dsimp; ring

theorem boost_inv {r : ℝ} (hr : 0 < r) (p : Point) : boost r⁻¹ (boost r p) = p := by
  simp [hr.ne', boost]

theorem boost_region {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    boost r '' region f = region (r • f) := by
  have he : boost r '' region f = boost r⁻¹ ⁻¹' region f := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [mem_preimage, boost_inv hr] using hq
    · exact fun hp => ⟨_, hp, by simpa using boost_inv (inv_pos.mpr hr) p⟩
  have hraw (p : Point) (y : ℝ) : cover (boost r p) y = r * cover p y := by
    simp only [cover, boost, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hi : boost r '' raw f = raw (r • f) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨div_pos hq.1 hr, fun y => ?_⟩
      rw [hraw, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hq.2 y) hr.le
    · intro hp
      have hk : boost r (boost r⁻¹ p) = p := by simpa using boost_inv (inv_pos.mpr hr) p
      refine ⟨boost r⁻¹ p, ⟨div_pos hp.1 (inv_pos.mpr hr), fun y => ?_⟩, hk⟩
      apply le_of_mul_le_mul_left _ hr
      rw [← hraw, hk]
      exact hp.2 y
  apply Set.Subset.antisymm
  · refine interior_maximal ?_ ?_
    · rw [← hi]
      exact image_mono interior_subset
    · rw [he]
      exact (isOpen_region _).preimage (continuous_boost _)
  · intro p hp
    have hk : boost r (boost r⁻¹ p) = p := by simpa using boost_inv (inv_pos.mpr hr) p
    refine ⟨_, ?_, hk⟩
    have hsub : boost r ⁻¹' region (r • f) ⊆ raw f := by
      intro x hx
      have hx' : boost r x ∈ raw (r • f) := interior_subset hx
      rw [← hi] at hx'
      obtain ⟨y, hy, hxy⟩ := hx'
      have h := congrArg (boost r⁻¹) hxy
      rw [boost_inv hr, boost_inv hr] at h
      rwa [← h]
    exact interior_maximal hsub ((isOpen_region _).preimage (continuous_boost _))
      (show boost r (boost r⁻¹ p) ∈ _ from hk.symm ▸ hp)

theorem boost_weyl {r : ℝ} (hr : 0 < r) (a b : ℝ) (p : Point) :
    boost r (weylMove a b p) = weylMove a (r*b) (boost r p) := by
  simp only [boost, weylMove, nullMove]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> dsimp <;> field_simp

end UniqueCFT.Geometry.Wedge
end
