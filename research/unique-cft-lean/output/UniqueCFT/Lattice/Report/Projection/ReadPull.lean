module

public import UniqueCFT.Lattice.Report.Projection.Parity

/-! Radial readout of a recoded table. No physical domain condition
is imposed on the argument of the linear symmetry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open Filter QFTModel.Ising3D Radial
open scoped Classical Topology

variable {A : Type} [Fintype A] (w : Weight) (a : A) (u : Space A)

namespace Recoding

variable (R : Recoding A) (x : Site → A)

theorem term_pull (n : ℕ) :
    term w x (R.pull w a u) n =
      layer a (fun y => read w (R.act y) u) n ((around 0 n).restrict x) := by
  rw [term,pull_apply,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ w.pos.ne')]

theorem partial_pull (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), term w x (R.pull w a u) n =
      read w (R.act (cut a m x)) u := by
  induction m with
  | zero => rw [Finset.sum_range_one,term_pull,layer]; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,term_pull,layer]
    change read w (R.act (cut a m x)) u + (read w (R.act (cut a (m+1) x)) u -
      read w (R.act (cut a m (cut a (m+1) x))) u) = _
    rw [cut_cut a x (Nat.le_succ m),add_sub_cancel]

theorem read_pull : read w x (R.pull w a u) = read w (R.act x) u := by
  apply tendsto_nhds_unique ((term_summable w x (R.pull w a u)).hasSum.tendsto_sum_nat)
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr w.pos.le) w.decay).comp (tendsto_add_atTop_nat 1)).mul_const
      (2*w.cost*‖u‖)
  rw [zero_mul] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun m => ?_) ht)
  rw [Real.dist_eq,partial_pull]
  change _ ≤ w.value⁻¹^(m+1) * _
  rw [inv_pow,le_inv_mul_iff₀ (pow_pos w.pos _)]
  exact read_diff w u (R.localize m _ _ (fun _ hj => cut_eq a _ hj))

end Recoding

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}

set_option synthInstance.maxHeartbeats 100000 in
theorem read_symmetry (a : P.menu.A) (x : Site → P.menu.A) (u : Space P.menu.A) :
    read w x (symmetry P w a u) =
      (1/2:ℝ) • (read w x u + (read w (P.menu.flip ∘ x) u -
        read w (P.menu.flip ∘ Function.update x 0 a) u)) := by
  simp only [symmetry,reversal,smul_apply,add_apply,sub_apply,ContinuousLinearMap.id_apply,map_smul,map_add,map_sub,
    Recoding.read_pull]
  rfl

end UniqueCFT.Report.Projection
end
