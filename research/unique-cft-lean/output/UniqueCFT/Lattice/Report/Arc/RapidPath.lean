module

public import UniqueCFT.Lattice.Report.Arc.ReadBounds
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! The polynomial cost of translating a path and summing over
its steps can be absorbed in higher spatial seminorms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Path

open QFTModel.Ising3D Projection Null
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {Y : Type} (F : ↥(localized Y)) (a : Y)

theorem visit_estimate (p : ℕ) (z : Probe Y) (i : Fin 3) (j : Site) {n : ℕ}
    (hn : n ∈ Finset.range (j i).natAbs) :
    scale j^6 * (z.weight^p * |z.read (orderedChange a F.val j ∘ shift (visit i j n))|) ≤
      2 * localCost F p (6+p) := by
  have hj := mem_box_iff_latticeRadius_le.mp (visit_mem i j (Finset.mem_range.mp hn).le)
  have he : 1+(latticeRadius (visit i j n):ℝ) ≤ scale j :=
    add_le_add_right (Nat.cast_le.mpr hj) _
  have hp := scale_pos j
  refine (mul_le_mul_of_nonneg_left (translated_bound (visit i j n) (changeLocal F a j) p z)
    (pow_nonneg hp.le _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he p) zero_le_two)
    (apply_nonneg _ _)) (pow_nonneg hp.le _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (change_bound F a p (6+p) j)
    zero_le_two)
  rw [pow_add]
  ring

theorem path_estimate (p : ℕ) (z : Probe Y) (i : Fin 3) (j : Site) :
    z.weight^p * |z.read (term a F.val i j)| ≤ 2 * localCost F p (6+p) * tail j := by
  let v (n : ℕ) := orderedChange a F.val j ∘ shift (visit i j n)
  have he : term a F.val i j = weight i j • (∑ n ∈ Finset.range (j i).natAbs, v n) := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    rfl
  have hw : |weight i j| = 1 := by unfold weight; split <;> simp
  have hj := scale_pos j
  have hz := z.positive
  rw [he,map_smul,map_sum,smul_eq_mul,abs_mul,hw,one_mul]
  apply majorize
  rw [← mul_le_mul_iff_right₀ hj,← mul_assoc,← pow_succ']
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs _ _) (by positivity)) (by positivity)).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine (Finset.sum_le_sum (fun n hn => visit_estimate F a p z i j hn)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (coord_bound j i)).trans (le_add_of_nonneg_left zero_le_one))
    (mul_nonneg zero_le_two (localCost_nonneg F _ _))

theorem path_summable (i : Fin 3) (x : Site → Y) :
    Summable (fun j => term a F.val i j x) := by
  refine Summable.of_norm_bounded
    (tail_summable.mul_left (2 * localCost F 0 (6+0))) fun j => ?_
  simpa only [Real.norm_eq_abs,pow_zero,one_mul,Probe.point_apply] using
    path_estimate F a 0 (.point x) i j

theorem path_localized (i : Fin 3) :
    (fun x => ∑' j, term a F.val i j x) ∈ localized Y := by
  intro p
  let g (j : Site) := 2 * localCost F p (6+p) * tail j
  have hg : Summable g := tail_summable.mul_left _
  have hh (z : Probe Y) :
      HasSum (fun j => z.read (term a F.val i j))
        (z.read (fun x => ∑' j, term a F.val i j x)) := by
    cases z with
    | point x => exact (path_summable F a i x).hasSum
    | variation m x y h =>
      exact (path_summable F a i x).hasSum.sub (path_summable F a i y).hasSum
  refine ⟨∑' j, g j,tsum_nonneg (fun j => mul_nonneg
    (mul_nonneg zero_le_two (localCost_nonneg F _ _)) (by unfold tail; have := scale_pos j; positivity)),
    fun z => ?_⟩
  have hz := z.positive
  refine le_of_tendsto_of_tendsto ((hh z).abs.const_mul (z.weight^p)) hg.hasSum
    (.of_forall fun S => ?_)
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => path_estimate F a p z i j

end UniqueCFT.Report.Arc.Path
end
