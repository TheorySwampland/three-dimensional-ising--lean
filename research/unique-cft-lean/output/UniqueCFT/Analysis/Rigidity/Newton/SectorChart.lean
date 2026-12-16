module

public import UniqueCFT.Analysis.Rigidity.Newton.SectorEscape
import Mathlib.Tactic.Linarith

/-! The moving-base path and the fixed-base escape are controlled by
one price. The parameter input to the angular map is a translated
point, so the chart need not be centered at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Sector.Data

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E × (ℝ × ℝ) → ℝ} {i : Sector} {a : E} (p : Data i v a)

def flow (p : Data i v a) : Flow i (centered a v) := by
  let L := max p.C (max (40*p.K^2*p.D) (p.K+1))
  have hc : p.C ≤ L := le_max_left _ _
  have hd : 40*p.K^2*p.D ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hk : p.K+1 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hl : 40*p.K^2 ≤ L :=
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) (sq_nonneg _)) p.cost).trans hd
  refine ⟨p.R,L,p.α,p.regular.pos,p.price.trans hc,p.power,
    fun t y r u => drift p.regular i t y (t • y) r u,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy r hr u hu t ht
    exact drift_norm _ _ hy ((scale_norm ht y).trans_lt hy) hr hu ht
  · intro y r u
    rw [one_smul,drift_one]
  · intro y hy r hr u hu t ht
    exact (p.drift_height hy ((scale_norm ht y).trans_lt hy) hr hu ht).trans
      (mul_le_mul_of_nonneg_right hc (p.nonneg _))
  · intro y hy r hr u hu s hs t ht
    exact (drift_speed p.regular i hy hr hu hs ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
        ((norm_nonneg _).trans (le_max_left _ _))) (abs_nonneg _))
  · intro y hy r hr u hu z hz d hd' w hw t ht
    exact (drift_space p.regular i hy hr hu hz hd' hw ht).trans
      (mul_le_mul_of_nonneg_right hl ((norm_nonneg _).trans (le_max_left _ _)))
  · intro y hy r hr u hu t ht
    exact (drift_side p.regular i hy ((scale_norm ht y).trans_lt hy) hr hu ht).trans
      (mul_le_mul_of_nonneg_right hk (mul_nonneg hr.1 (sub_nonneg.mpr (abs_le.mpr hu))))
  intro y hy r hr u hu β hb
  exact p.escape hc hd hy hr hu hb

end UniqueCFT.Rigidity.Newton.Sector.Data
end
