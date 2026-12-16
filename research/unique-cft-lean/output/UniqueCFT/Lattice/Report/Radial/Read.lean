module

public import UniqueCFT.Lattice.Report.Radial.State

/-! Recover every rooted log-ratio by a continuous linear map, with
one norm bound valid simultaneously at every exterior table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open scoped Topology ENNReal Classical

namespace Radial

variable {A : Type} [Fintype A] (w : Weight) (x : Site → A)

def Weight.cost := (1 - w.value⁻¹)⁻¹

theorem Weight.decay : w.value⁻¹ < 1 := inv_lt_one_of_one_lt₀ w.lo

theorem Weight.cost_pos : 0 < w.cost := inv_pos.mpr (sub_pos.mpr w.decay)

def term (u : Space A) (n : ℕ) : ℝ :=
  w.value⁻¹ ^ n * u n ((around 0 n).restrict x)

theorem term_le (u : Space A) (n : ℕ) : ‖term w x u n‖ ≤ w.value⁻¹ ^ n * ‖u‖ := by
  have hp := pow_nonneg (inv_nonneg.mpr w.pos.le) n
  rw [term,norm_mul,Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm _ _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero u n)) hp

theorem term_summable (u : Space A) : Summable (term w x u) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (inv_nonneg.mpr w.pos.le) w.decay).mul_right ‖u‖)
    (term_le w x u)

theorem read_le (u : Space A) : ‖∑' n, term w x u n‖ ≤ w.cost * ‖u‖ :=
  tsum_of_norm_bounded
    ((hasSum_geometric_of_lt_one (inv_nonneg.mpr w.pos.le) w.decay).mul_right ‖u‖)
    (term_le w x u)

def read : Space A →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => ∑' n, term w x u n
      map_add' := by
        intro u v
        rw [← (term_summable w x u).tsum_add (term_summable w x v)]
        exact tsum_congr fun _ => mul_add _ _ _
      map_smul' := by
        intro c u
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun _ => mul_left_comm _ _ _ }
    w.cost (read_le w x)

theorem read_dist (u v : Space A) :
    dist (read w x u) (read w x v) ≤ w.cost * dist u v := by
  rw [dist_eq_norm, ← (read w x).map_sub, dist_eq_norm]
  exact read_le w x _

end Radial

open Radial

namespace Allowed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t : ℕ} (W : Allowed P s) (w : Weight) (a : P.menu.A) (x : Site → P.menu.A)

theorem term_radial (n : ℕ) :
    term w x (W.radial w a) n = layer a (W.q a) n ((around 0 n).restrict x) := by
  rw [term,radial_apply,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ w.pos.ne')]

theorem partial_radial (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), term w x (W.radial w a) n = W.q a (cut a m x) := by
  induction m with
  | zero => rw [Finset.sum_range_one,term_radial,layer]; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,term_radial,layer]
    change W.q a (cut a m x) + (W.q a (cut a (m+1) x) -
      W.q a (cut a m (cut a (m+1) x))) = _
    rw [cut_cut a x (Nat.le_succ m),add_sub_cancel]

theorem q_cut_limit : Tendsto (fun n => W.q a (cut a n x)) atTop (𝓝 (W.q a x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun n => (Real.dist_eq _ _).trans_le (W.q_variation (n := n) a (fun _ h => cut_eq a x h)))
  simpa only [zero_div,mul_zero] using
    (P.tendsto_tail.div_const (P.menu.floor / 2)).const_mul 2

theorem read_radial : read w x (W.radial w a) = W.q a x := by
  apply tendsto_nhds_unique ((term_summable w x (W.radial w a)).hasSum.tendsto_sum_nat)
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (W.q_cut_limit a x).congr fun n => (W.partial_radial w a x n).symm

theorem q_dist (U : Allowed P t) :
    dist (W.q a x) (U.q a x) ≤ w.cost * dist (W.radial w a) (U.radial w a) := by
  simpa only [read_radial] using read_dist w x (W.radial w a) (U.radial w a)

end Allowed
end UniqueCFT.Report
end
