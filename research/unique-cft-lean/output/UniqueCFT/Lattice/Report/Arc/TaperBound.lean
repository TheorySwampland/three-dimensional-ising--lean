module

public import UniqueCFT.Lattice.Report.Arc.Band
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Only the annulus remains after either of the two translation
differences. Its radius bounds do not depend on the fixed offset. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Rigidity.Profile Filter Real

variable {n : ℕ} (hn : 2 ≤ n)

private theorem taper_distinct (j : ℕ) (u : Position) (hu : 2*‖u‖ ≤ (n:ℝ)^j)
    (z : Site) (he : taper hn j u z ≠ taper hn j 0 z) :
    (n:ℝ)^j/2 ≤ ‖realPoint z‖ ∧ ‖realPoint z‖ ≤ 4*(n:ℝ)^j := by
  have hp := scale_pos hn j
  rw [taper_apply,taper_apply,add_zero] at he
  constructor
  · by_contra! hl
    apply he
    rw [radialCut_cutoff.near hp (by linarith only [hu,hl,norm_add_le (realPoint z) u] :
      ‖realPoint z + u‖ ≤ (n:ℝ)^j),radialCut_cutoff.near hp (by linarith only [hl,hp])]
  · by_contra! hh
    have hm := norm_sub_le (realPoint z + u) u
    rw [add_sub_cancel_right] at hm
    apply he
    rw [radialCut_cutoff.far hp (by linarith only [hu,hh,hm,hp] :
      2*(n:ℝ)^j < ‖realPoint z+u‖),radialCut_cutoff.far hp (by linarith only [hh,hp])]

theorem taper_first (u : Position) :
    BandWeight n 1 (fun j => taper hn j u - taper hn j 0) := by
  obtain ⟨C,hC,hf⟩ := radialCut_cutoff.first_difference
  refine ⟨C*‖u‖ + 1,by positivity,?_⟩
  filter_upwards [scale_large hn (2*‖u‖)] with j hj z hz
  have he : taper hn j u z ≠ taper hn j 0 z :=
    sub_ne_zero.mp (Finsupp.mem_support_iff.mp hz)
  have ha := taper_distinct hn j u hj z he
  refine ⟨ha.1,ha.2,?_⟩
  have hp := scale_pos hn j
  rw [Finsupp.sub_apply,taper_apply,taper_apply,add_zero,smul_add,pow_one]
  refine (mul_le_mul_of_nonneg_left (hf _ _) hp.le).trans ?_
  rw [norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_left_comm,
    mul_inv_cancel_left₀ hp.ne']
  exact le_add_of_nonneg_right one_pos.le

theorem taper_second (u : Position) :
    BandWeight n 2 (fun j => taper hn j u + taper hn j (-u) -
      (taper hn j 0 + taper hn j 0)) := by
  obtain ⟨C,hC,hf⟩ := radialCut_cutoff.second_difference
  refine ⟨C*‖u‖^2+1,by positivity,?_⟩
  filter_upwards [scale_large hn (2*‖u‖)] with j hj z hz
  have ha : (n:ℝ)^j/2 ≤ ‖realPoint z‖ ∧ ‖realPoint z‖ ≤ 4*(n:ℝ)^j := by
    by_cases he : taper hn j u z = taper hn j 0 z
    · refine taper_distinct hn j (-u) (by rwa [norm_neg]) z (fun h => ?_)
      have hh := Finsupp.mem_support_iff.mp hz
      rw [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.add_apply,he,h,sub_self] at hh
      exact hh rfl
    exact taper_distinct hn j u hj z he
  refine ⟨ha.1,ha.2,?_⟩
  have hp := scale_pos hn j
  simp only [Finsupp.sub_apply,Finsupp.add_apply,taper_apply,add_zero,smul_add,smul_sub,
    ← sub_eq_add_neg,← two_mul]
  refine (mul_le_mul_of_nonneg_left (hf _ _) (sq_nonneg _)).trans ?_
  rw [norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_pow,inv_pow,mul_left_comm,
    mul_inv_cancel_left₀ (sq_pos_of_pos hp).ne']
  exact le_add_of_nonneg_right one_pos.le

end UniqueCFT.Report.Arc
end
