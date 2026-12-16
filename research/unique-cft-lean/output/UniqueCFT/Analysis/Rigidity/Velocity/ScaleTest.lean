module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleAverage
public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleReserve
public import UniqueCFT.Analysis.Rigidity.Velocity.IncrementVariance
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! A common radial profile rules out all weighted obstructions to a new
linear test. The cost is independent of the number of sample points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Blend

open Finset

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {u : ℝ → ℝ} {C L ε A D m a : ℝ} {x v : ι → E} {y : E} {g : E →L[ℝ] ℝ}
    {p : ι → ℝ}

theorem test (h : Blend u C L) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hD : 0 ≤ D) (hr : ∀ r, |u r-A| ≤ D) (hB : D+(2*L+ε) ≤ A-m)
    (ha : ∀ i, a ≤ g (v i+ray u (y-x i)) + ‖g‖*(ε*‖y-x i‖)) :
    a ≤ g ((∑ i, p i • v i) + A • (y-∑ i, p i • x i)) + ‖g‖*Real.sqrt
      ((A-m)^2*‖y-∑ i,p i • x i‖^2+((A-m)^2-D^2)*(∑ i,p i*‖x i-∑ j,p j • x j‖^2)) := by
  let b := ∑ i,p i • v i
  let w := y-∑ i,p i • x i
  let q := ∑ i,p i*‖x i-∑ j,p j • x j‖^2
  let s := Real.sqrt (‖w‖^2+q)
  have hq : 0 ≤ q := sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have he : ∑ i,p i*‖y-x i‖^2 = s^2 := (Increment.variance ht x y).trans
    (Real.sq_sqrt (add_nonneg (sq_nonneg _) hq)).symm
  have hm : a ≤ g (b + u (Real.log s) • w) + ‖g‖*((2*L+ε)*s) :=
    h.mean_rate hL hε hp ht (Real.sqrt_nonneg _) he ha
  have hf := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (g.le_opNorm ((u (Real.log s)-A) • w)))
  rw [norm_smul,Real.norm_eq_abs,
    show (u (Real.log s)-A) • w = (b+u (Real.log s) • w)-(b+A • w) by module,map_sub] at hf
  have hg := hf.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hr (Real.log s)) (norm_nonneg _)) (norm_nonneg _))
  have hb : D*‖w‖+(2*L+ε)*s ≤ Real.sqrt ((A-m)^2*‖w‖^2+((A-m)^2-D^2)*q) :=
    reserve hD (norm_nonneg _) (by linarith only [hL,hε]) hq hB
  change a ≤ g (b+A • w)+‖g‖*Real.sqrt ((A-m)^2*‖w‖^2+((A-m)^2-D^2)*q)
  linarith only [hm,hg,mul_le_mul_of_nonneg_left hb (norm_nonneg g)]

end UniqueCFT.Rigidity.Velocity.Blend
end
