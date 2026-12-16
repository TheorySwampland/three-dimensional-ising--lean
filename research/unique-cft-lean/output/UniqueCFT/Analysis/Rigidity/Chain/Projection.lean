module

public import UniqueCFT.Analysis.Rigidity.Chain.Tile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Project the two legs of a triangle to the horizontal space and
the vertical line. A shear removes the purely vertical contribution
when that component controls the first leg. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tile

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem vertical_shear (u w : X × ℝ) :
    ∃ s : ℝ, ‖u‖*‖w-s • u‖ ≤
      ‖u.1‖*‖w.1‖ + ‖u.1‖*|w.2| + |u.2| * ‖w.1‖ := by
  rw [Prod.norm_def,Real.norm_eq_abs]
  rcases le_or_gt |u.2| ‖u.1‖ with hu|hu
  · refine ⟨0,?_⟩
    rw [max_eq_left hu,zero_smul,sub_zero,Prod.norm_def,Real.norm_eq_abs]
    have hw := max_le (le_add_of_nonneg_right (abs_nonneg w.2))
      (le_add_of_nonneg_left (norm_nonneg w.1))
    refine le_trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) ?_
    rw [mul_add]
    exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hp := (norm_nonneg _).trans_lt hu
  have hn := abs_pos.mp hp
  refine ⟨w.2/u.2,?_⟩
  rw [max_eq_right hu.le,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,div_mul_cancel₀ _ hn,sub_self,norm_zero,max_eq_left (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp.le).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_div,mul_add,← mul_assoc |u.2|,mul_div_cancel₀ _ hp.ne']
  linarith only [mul_nonneg (norm_nonneg u.1) (norm_nonneg w.1)]

theorem area_vertical (x y z : X × ℝ) :
    ∃ s : ℝ, (Tile.mk x y z s).area ≤
      ‖(y-x).1‖*‖(z-x).1‖ + ‖(y-x).1‖*|(z-x).2| + |(y-x).2| * ‖(z-x).1‖ :=
  vertical_shear (y-x) (z-x)

end UniqueCFT.Rigidity.Chain.Tile
end
