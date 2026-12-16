module

public import UniqueCFT.Lattice.Transfer.Shell
public import UniqueCFT.Lattice.Report.Annulus
import UniqueCFT.Lattice.Observation.CellSupport
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A site on the cubic shell has a nearest coarse center on the same
face. Outside the pinned cubes another coordinate must approach a joint
of two cells. The use of the floor in the pinning radius is exact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Seam

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

variable {a s r : ℝ} {D : ℕ} {A : Finset Site}

private theorem round_bound (y : ℝ) : |y - ⌊y + 1/2⌋| ≤ (1 : ℝ) / 2 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (y + 1/2), Int.lt_floor_add_one (y + 1/2)]

private theorem round_range {y : ℝ} (h : |y| ≤ 2) : |(⌊y + 1/2⌋ : ℝ)| ≤ 2 := by
  rw [abs_le] at h ⊢
  have hlo := Int.floor_mono (show (-2 : ℝ) ≤ y + 1/2 by linarith)
  have hhi := Int.floor_mono (show y + 1/2 ≤ (5/2 : ℝ) by linarith)
  norm_num at hlo hhi
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private theorem round_face {y : ℝ} (h : |y| = 2) : (⌊y + 1/2⌋ : ℝ) = y := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp h with h | h <;> rw [h] <;> norm_num

theorem shell_norm (ha : 0 < a) (hd : a * (D : ℝ) = 1) {x : Site}
    (hx : x ∈ Transfer.shell 0 (2*D)) : ‖latticePoint a x‖ = 2 := by
  rw [Transfer.mem_shell, sub_zero] at hx
  rw [Annulus.physical_norm ha, hx, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm, hd, mul_one]

theorem nearest_on_face {v : Fin 3 → ℝ} (hv : ‖v‖ = 2) :
    ∃ (z : Site) (i : Fin 3), latticeRadius z = 2 ∧ v i = z i ∧
      ∀ j, |v j - z j| ≤ 1/2 := by
  let z : Site := fun j => ⌊v j + 1/2⌋
  have hbound (j : Fin 3) : |v j| ≤ 2 := (norm_le_pi_norm v j).trans_eq hv
  have h : ¬∀ i, ‖v i‖ < 2 := fun h =>
    (lt_irrefl (2 : ℝ)) (hv.symm.trans_lt
      ((pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)).mpr h))
  obtain ⟨i, hi⟩ := not_forall.mp h
  have he : |v i| = 2 := le_antisymm (hbound i) (le_of_not_gt hi)
  have hiz : (z i : ℝ) = v i := round_face he
  refine ⟨z, i, ?_, hiz.symm, fun j => round_bound _⟩
  have hs : ‖latticePoint 1 z‖ = 2 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr fun j => ?_
      simpa only [latticePoint, one_mul, Real.norm_eq_abs, z] using round_range (hbound j)
    · apply le_trans _ (norm_le_pi_norm _ i)
      simp only [latticePoint, one_mul, Real.norm_eq_abs, hiz, he, le_refl]
  rw [Annulus.physical_norm (by norm_num : (0 : ℝ) < 1), one_mul] at hs
  exact_mod_cast hs

theorem shell_seam (ha : 0 < a) (hd : a * (D : ℝ) = 1) (hr : 0 < r)
    (hp : ∀ z : Site, latticeRadius z = 2 → translate (D • z) (Annulus.core r a) ⊆ A)
    {x : Site} (hx : x ∈ Transfer.shell 0 (2*D) \ A) :
    ∃ (z : Site) (i j : Fin 3), latticeRadius z = 2 ∧ i ≠ j ∧
      latticePoint a x i = z i ∧ r < |latticePoint a x j - z j| ∧
        |latticePoint a x j - z j| ≤ 1/2 := by
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨z,i,hz,hi,hc⟩ := nearest_on_face (shell_norm ha hd hx)
  have hout : ¬∀ j, |latticePoint a x j - z j| ≤ r := by
    intro h
    apply hn
    apply hp z hz
    rw [mem_translate, Annulus.mem_core_iff ha hr]
    refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun j => ?_
    simpa only [latticePoint, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul D (z j), Int.cast_sub,
      Int.cast_mul, Int.cast_natCast, mul_sub, ← mul_assoc, hd, one_mul, Real.norm_eq_abs] using h j
  obtain ⟨j,hj⟩ := not_forall.mp hout
  refine ⟨z,i,j,hz,?_,hi,lt_of_not_ge hj,hc j⟩
  rintro rfl
  exact hj (by rw [hi, sub_self, abs_zero]; exact hr.le)

end UniqueCFT.Report.Seam
end
