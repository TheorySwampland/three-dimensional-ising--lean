module

public import UniqueCFT.Lattice.Report.Arc.Separation.Rows
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-! The pointwise separation estimate upgrades to every spatial
seminorm by interpolation with one polynomial bound at twice its
order. Thus no exponent in the diameter depends on the decay order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation.Scale

open QFTModel.Ising3D Null
open scoped TensorProduct

variable {ι : Type*} {s : Scale ι} {A Y : Type} [CommRing A] [Algebra ℝ A]

theorem gauge_square {B : ℝ} (hB : 0 ≤ B) (f : ↥(localized Y))
    (hf : ∀ x, |f.val x| ≤ B) (p : ℕ) :
    Null.gauge p f ^ 2 ≤ 2*B * Null.gauge (2*p) f := by
  have h := mul_nonneg (mul_nonneg zero_le_two hB)
    (show 0 ≤ Null.gauge (2*p) f from apply_nonneg _ _)
  rw [←Real.le_sqrt (apply_nonneg _ _) h]
  refine gauge_le _ _ (Real.sqrt_nonneg _) fun z => ?_
  have hh : |z.read f.val| ≤ 2*B := by
    cases z with
    | point x => exact (hf x).trans (le_mul_of_one_le_left hB one_le_two)
    | variation m x y he =>
      rw [Probe.variation_apply,two_mul]
      exact (abs_sub _ _).trans (add_le_add (hf x) (hf y))
  rw [Real.le_sqrt (mul_nonneg (pow_nonneg z.positive.le _) (abs_nonneg _)) h]
  refine le_trans ?_ (mul_le_mul hh (gauge_bound (2*p) f z)
    (mul_nonneg (pow_nonneg z.positive.le _) (abs_nonneg _)) (mul_nonneg zero_le_two hB))
  rw [mul_pow,← pow_mul,Nat.mul_comm,mul_left_comm,sq]

theorem upgrade [Nonempty Y] {F : ι → A ⊗[ℝ] ↥(localized Y)}
    (h : s.coarse.Rows F)
    (hv : (s.pull Prod.fst).Value (fun z : ι × (Site → Y) => eval z.2 (F z.1))) :
    s.Rows F := by
  intro l p
  obtain ⟨B,hB,hb⟩ := uniform (hv l)
  refine Bound.of_square (((hB.const_mul 2).mul (h l (2*p))).le fun i => ?_)
  rw [abs_of_nonneg (sq_nonneg _)]
  have hb' : ∀ x, |(coefficient l (F i)).val x| ≤ B i := fun x => by
    rw [←eval_coefficient]
    exact hb i x
  exact gauge_square ((abs_nonneg _).trans (hb' (Classical.arbitrary _))) _ hb' _

end UniqueCFT.Report.Arc.Separation.Scale
end
