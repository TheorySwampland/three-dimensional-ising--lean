module

public import UniqueCFT.Lattice.Collision.ModulusLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Complete separated boxes for the pointwise regularity estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open QFTInfra.Foundation Mixing Overlap Observation.Collision IsingI.Harnack

/-- Configurations separated from each other and the complement of V. -/
def interior (V : Set (Point 2)) (n : ℕ) (r : ℝ) : Set (Fin n → Point 2) :=
  {x | Observation.Collision.Separated r x} ∩
    Set.univ.pi (fun _ => {z | ∀ u ∉ V, r ≤ dist z u})

/-- A common radius for all separated positions. -/
structure Resolution (R w : ℝ) (t : ℕ) : Prop where
  pos : 0 < w
  small : w ≤ 1
  fine : 512 ≤ w * R
  depth : Depth 32 (w * R) t

variable {D : Finset Site} {R r w : ℝ} {V : Set (Point 2)}
    {n t : ℕ} {x y : Fin n → Point 2}

namespace Resolution

variable (h : Resolution R w t)
include h

theorem positive : 0 < R :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.fine) h.pos.le

theorem fits : Fits 64 R w t :=
  h.depth.fits (by norm_num) (by norm_num) h.positive h.small h.pos
    (by norm_num)

theorem contained (hr : w ≤ r) (hx : x ∈ interior V n r) (i : Fin n) (j : Site)
    (hj : latticeRadius (j - evenSite R (x i)) ≤ t) : latticePoint R⁻¹ j ∈ V := by
  have h₁ := physical_lattice_distance h.positive (evenSite R (x i)) j
  have h₂ := evenSite_close h.positive (x i)
  have hd : dist (x i) (latticePoint R⁻¹ j) ≤ (t : ℝ) / R + R⁻¹ := by
    rw [dist_comm, dist_eq_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (latticePoint R⁻¹ (evenSite R (x i))) _).trans
      (add_le_add ?_ ?_)
    · rw [h₁]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) h.positive.le
    · exact h₂
  have ht : (t : ℝ) / R + R⁻¹ < w := by
    rw [← one_div R, ← add_div, div_lt_iff₀ h.positive]
    linarith [h.depth.upper, h.fine]
  by_contra hn
  exact (not_lt.mpr (hr.trans (hx.2 i (Set.mem_univ _) _ hn))) (hd.trans_lt ht)

theorem separated (hr : w ≤ r) (hx : x ∈ interior V n r) (i j : Fin n)
    (hj : j ≠ i) : inside D (evenSite R (x j)) t ⊆ outside D (evenSite R (x i)) t := by
  apply inside_subset_outside
  rw [radius_symm (evenSite R (x i))]
  have hs := (evenSite_distance h.positive (x i) (x j)).1
  have hd := mul_le_mul_of_nonneg_left (hr.trans (hx.1 i j hj)) h.positive.le
  exact_mod_cast (show (t : ℝ) + t ≤ latticeRadius (evenSite R (x j) - evenSite R (x i))
    by linarith [h.depth.upper, h.fine])

theorem close (hxy : dist x y ≤ w / 256) (i : Fin n) :
    latticeRadius (evenSite R (y i) - evenSite R (x i)) ≤ t / 2 := by
  have h₁ := (evenSite_distance h.positive (x i) (y i)).2
  have h₂ := mul_le_mul_of_nonneg_left
    ((dist_pi_le_iff dist_nonneg).mp (le_refl (dist x y)) i |>.trans hxy) h.positive.le
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  exact_mod_cast (show (latticeRadius (evenSite R (y i) - evenSite R (x i)) : ℝ) * 2 ≤ t
    by linarith [h.depth.lower, h.fine])

theorem gap (x y : Fin n → Point 2) (i : Fin n) :
    (latticeRadius (evenSite R (y i) - evenSite R (x i)) : ℝ) / t ≤
      (64 / w) * (dist x y + 2 / R) := by
  have hR := h.positive
  have hw := h.pos
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr h.fits.pos
  have hu := (evenSite_distance hR (x i) (y i)).2
  have hv := mul_le_mul_of_nonneg_left
    ((dist_pi_le_iff dist_nonneg).mp (le_refl (dist x y)) i) hR.le
  have h₁ : (R / (t : ℝ)) ≤ 64 / w := by
    rw [div_le_div_iff₀ ht hw, mul_comm R]
    linarith [h.depth.lower]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ dist x y + 2 / R by positivity))
  rw [div_mul_eq_mul_div, mul_add, mul_div_cancel₀ _ hR.ne']
  exact div_le_div_of_nonneg_right (hu.trans (add_le_add_left hv _)) ht.le

end Resolution
end UniqueCFT.Lattice.Collision
end
