module

public import UniqueCFT.Lattice.Report.Speed.Log
public import UniqueCFT.Lattice.Report.Push
public import UniqueCFT.Lattice.Report.Response.Block.Mass
import Mathlib.Tactic.Ring

/-! Log likelihood of the actual update when only the gain changes.
The cost per coarse letter is independent of the block ratio and of
the fine table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Real Response.Block
open scoped Classical

variable {A : Type} {H : A → ℝ} {n : ℕ}

theorem Response.Block.abs_U_le (hn : 0 < n) (hH : ∀ a, |H a| ≤ 1)
    (f : RealTest) (x : Table n A) : |U n f H x| ≤ supBound f := by
  have hs : (∑ i : Index n, |weight n f i.val * H (x i)|) ≤ ∑ _ : Index n, supBound f := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hH _)).trans (weight_le _ _ _)
  rw [U,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)^3)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hs)
    (by positivity : 0 ≤ ((n:ℝ)^3)⁻¹)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe,cell_card,Nat.cast_pow,
    inv_mul_cancel_left₀ (by positivity)]

namespace Formula

variable [Fintype A] {φ : A → A} {r m : ℝ} (F : Formula φ r m)

def gainCost : ℝ :=
  (∑ b : A, ((F.regular b).1.choose : ℝ)) * (∑ j, supBound (F.test j)) / m

theorem gainCost_nonneg (hm : 0 < m) : 0 ≤ F.gainCost :=
  div_nonneg (mul_nonneg (Finset.sum_nonneg (fun b _ => (F.regular b).1.choose.property))
    (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)) hm.le

private theorem log_block_gain_sub (hm : 0 < m) (hn : 0 < n) (hH : ∀ a, |H a| ≤ 1)
    (x : Table n A) (b : A) (t u : ℝ) :
    log ((F.block n t H x).mass b) - log ((F.block n u H x).mass b) ≤ F.gainCost * dist t u := by
  have h := F.mass_change b (fun i => t * U n (F.test i) H x)
    (fun i => u * U n (F.test i) H x)
  refine (log_gap_of_floor (Law.positive _ _) hm (F.block_lower n u H x b) h).trans ?_
  have hk := Finset.single_le_sum (f := fun c : A => ((F.regular c).1.choose : ℝ))
    (fun c _ => (F.regular c).1.choose.property) (Finset.mem_univ b)
  have ht : (∑ i, |t * U n (F.test i) H x - u * U n (F.test i) H x|) ≤
      ∑ i, dist t u * supBound (F.test i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sub_mul,abs_mul,Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (abs_U_le hn hH _ _) (abs_nonneg _)
  rw [← Finset.mul_sum] at ht
  exact (div_le_div_of_nonneg_right
    (mul_le_mul hk ht (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      ((F.regular b).1.choose.property.trans hk)) hm.le).trans_eq (by unfold gainCost; ring)

theorem log_block_gain_dist (hm : 0 < m) (hn : 0 < n) (hH : ∀ a, |H a| ≤ 1)
    (x : Table n A) (b : A) (t u : ℝ) :
    dist (log ((F.block n t H x).mass b)) (log ((F.block n u H x).mass b)) ≤
      F.gainCost * dist t u := by
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨F.log_block_gain_sub hm hn hH x b t u,
    by rw [dist_comm t u]; exact F.log_block_gain_sub hm hn hH x b u t⟩

theorem log_record_gain_dist (hm : 0 < m) (hn : 0 < n) (hH : ∀ a, |H a| ≤ 1)
    (J S : Finset Site) (a : A) (y : Site → A) (x : ↥J → A) (t u : ℝ) :
    dist (log (((F.update hn t H).compile J a).probability S y x))
      (log (((F.update hn u H).compile J a).probability S y x)) ≤
      S.card * (F.gainCost * dist t u) := by
  let T := (F.update hn t H).compile J a
  let U := (F.update hn u H).compile J a
  change dist (log (T.probability S y x)) (log (U.probability S y x)) ≤ _
  rw [Real.dist_eq,BlockRule.probability,BlockRule.probability,
    log_prod (fun k _ => ((T.law k x).positive _).ne'),
    log_prod (fun k _ => ((U.law k x).positive _).ne'),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Real.dist_eq]
  exact F.log_block_gain_dist hm hn hH (fun i => Update.fill J a x (offset n k i).val) (y k) t u

end Formula
end UniqueCFT.Report
end
