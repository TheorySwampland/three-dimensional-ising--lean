module

public import UniqueCFT.Lattice.Report.Push
public import UniqueCFT.Lattice.Report.Response.Block.Mass
public import UniqueCFT.Lattice.Report.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A changed fine symbol affects the log likelihood of at most one
coarse observation. The constant is uniform over all report patterns,
including rare ones, and the gain is explicit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {A : Type} [Fintype A] {φ : A → A} {r m : ℝ}
    {n : ℕ} {H : A → ℝ}

omit [Fintype A] in
theorem Response.Block.U_change (hH : ∀ a, |H a| ≤ 1) (f : RealTest) (j : Index n)
    {x y : Table n A} (h : ∀ i, i ≠ j → x i = y i) :
    |U n f H x - U n f H y| ≤ ((n:ℝ)^3)⁻¹ * (supBound f * 2) := by
  rw [U, U, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun i _ hi => by rw [h i hi, sub_self]), ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)^3)⁻¹)]
  have hw := weight_le n f j.val
  have hp : 0 ≤ supBound f := (abs_nonneg _).trans hw
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hw ((abs_sub _ _).trans (by linarith only [hH (x j), hH (y j)]))
      (abs_nonneg _) hp) (by positivity)

namespace Formula

variable (F : Formula φ r m)

/-- Cost per observed symbol, before the overall gain and block volume. -/
def changeCost (b : A) : ℝ :=
  (((F.regular b).1.choose : ℝ) * ∑ i, supBound (F.test i) * 2) / m

theorem changeCost_nonneg (hm : 0 < m) (b : A) : 0 ≤ F.changeCost b :=
  div_nonneg (mul_nonneg (F.regular b).1.choose.property
    (Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg _ _) (by norm_num))) hm.le

theorem log_change (hm : 0 < m) (hH : ∀ a, |H a| ≤ 1) (t : ℝ)
    (j : Index n) {x y : Table n A} (h : ∀ i, i ≠ j → x i = y i) (b : A) :
    Real.log ((F.block n t H x).mass b) - Real.log ((F.block n t H y).mass b) ≤
      F.changeCost b * (|t| / (n:ℝ)^3) := by
  have hb := F.mass_change b (fun i => t * U n (F.test i) H x)
    (fun i => t * U n (F.test i) H y)
  apply (log_gap_of_floor (Law.positive _ _) hm (F.block_lower n t H y b) hb).trans
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (g := fun i => |t| * (((n:ℝ)^3)⁻¹ * (supBound (F.test i) * 2)))
      (fun i _ => ?_)) (F.regular b).1.choose.property) hm.le).trans_eq ?_
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (U_change hH (F.test i) j h) (abs_nonneg _)
  · rw [← Finset.mul_sum, ← Finset.mul_sum, changeCost]
    exact (show ∀ a b c d e : ℝ, a * (b * (c⁻¹ * d)) / e = a * d / e * (b / c) by
      intros
      ring) _ _ _ _ _

theorem compile_change (hm : 0 < m) (hH : ∀ a, |H a| ≤ 1) (t : ℝ)
    (hn : 0 < n) (a : A) (J : Finset Site) (j : ↥J) (x y : ↥J → A)
    (h : ∀ i, i ≠ j → x i = y i) (b : A) :
    let T := (F.update hn t H).compile J a
    let z := owner n j.val
    Real.log ((T.law z x).mass b) - Real.log ((T.law z y).mass b) ≤
      F.changeCost b * (|t| / (n:ℝ)^3) := by
  let z := owner n j.val
  let k : ↥(Seam.cell n z) := ⟨j.val, owner_mem hn j.val⟩
  apply F.log_change hm hH t ((offset n z).symm k)
  intro i hi
  have hne : (offset n z i).val ≠ j.val :=
    fun e => hi (((offset n z).eq_symm_apply).mpr (Subtype.ext e))
  change Update.fill J a x (offset n z i).val = Update.fill J a y (offset n z i).val
  unfold Update.fill
  split
  · exact h _ (fun e => hne (congrArg Subtype.val e))
  · rfl

end Formula
end UniqueCFT.Report
end
