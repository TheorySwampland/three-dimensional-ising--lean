module

public import UniqueCFT.Lattice.Report.Projection.Change
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A summable translated insertion defines an actual vector of the
radial Banach space. Reading that vector recovers the infinite series
of single-letter differences, without a truncation of the exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open Filter QFTModel.Ising3D Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology ENNReal

variable {A : Type} {r C : ℝ} {f : (Site → A) → ℝ} {w : Weight}

def total (a : A) (f : (Site → A) → ℝ) (x : Site → A) : ℝ :=
  ∑' i : Site, change a f i x

def cost (w : Weight) (r : ℝ) : ℝ :=
  4 * ∑' i : Site, (w.value^2*r)^latticeRadius i

def levels (w : Weight) (a : A) (f : (Site → A) → ℝ) (n : ℕ) (y : Table A n) : ℝ :=
  w.value^n * layer a (total a f) n y

theorem cost_nonneg (w : Weight) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cost w r :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

def bracket [Fintype A] (w : Weight) (a : A) (f : (Site → A) → ℝ) : Space A :=
  if h : Memℓp (levels w a f) ∞ then ⟨_,h⟩ else 0

namespace Decay

variable (hf : Decay r C f) (hw : w.value^2*r < 1)

include hf hw

theorem total_le (a : A) (x : Site → A) :
    |total a f x| ≤ cost w r * C := by
  have hp := hf.pos
  have hs := (summable_sites (by positivity) hw).mul_left (4*C)
  rw [total,← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hs.hasSum (fun i => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    refine (hf.change_le a i x).trans (mul_le_mul ?_ ?_ (by positivity)
      (mul_nonneg (by norm_num) hf.nonneg))
    · linarith only [hf.nonneg]
    exact pow_le_pow_left₀ hp.le (le_mul_of_one_le_left hp.le (one_le_pow₀ w.lo.le)) _
  rw [cost,tsum_mul_left]
  ring

theorem total_diff (a : A) (m : ℕ) (x y : Site → A) (he : ∀ j ∈ box m, x j = y j) :
    w.value^(m+1) * |total a f x - total a f y| ≤ cost w r * C := by
  have hp := hf.pos
  have hs := (summable_sites (by positivity) hw).mul_left (4*C)
  have hw₀ := w.pos
  rw [total,total,← (hf.change_summable a x).tsum_sub (hf.change_summable a y),
    ← abs_of_nonneg (show 0 ≤ w.value^(m+1) by positivity),← abs_mul,← tsum_mul_left,
    ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hs.hasSum (fun i => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ w.value^(m+1))]
    exact hf.weighted hw a i x y he
  rw [cost,tsum_mul_left]
  ring

theorem cut_diff (a : A) (m : ℕ) (x : Site → A) :
    w.value^(m+1) * |total a f (cut a m x) - total a f x| ≤ cost w r * C := by
  apply hf.total_diff hw
  intro j hj
  exact cut_eq a x (mem_around.mpr (by rw [sub_zero]; exact mem_box_iff_latticeRadius_le.mp hj))

variable [Fintype A]

theorem levels_le (a : A) (n : ℕ) :
    ‖levels w a f n‖ ≤ cost w r * C := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (cost_nonneg w hf.pos.le) hf.nonneg)).mpr
  intro y
  rw [Real.norm_eq_abs,levels,abs_mul,abs_of_pos (pow_pos w.pos _)]
  cases n with
  | zero => rw [pow_zero,one_mul,layer]; exact hf.total_le hw a _
  | succ n => rw [layer,abs_sub_comm]; exact hf.cut_diff hw a n _

theorem mem (a : A) : Memℓp (levels w a f) ∞ :=
  memℓp_infty ⟨_,Set.forall_mem_range.mpr (hf.levels_le hw a)⟩

theorem bracket_apply (a : A) (n : ℕ) (y : Table A n) :
    bracket w a f n y = w.value^n * layer a (total a f) n y := by
  rw [bracket,dite_eq_left (hf.mem hw a)]
  rfl

theorem norm_bracket (a : A) : ‖bracket w a f‖ ≤ cost w r * C := by
  rw [bracket,dite_eq_left (hf.mem hw a)]
  exact lp.norm_le_of_forall_le (mul_nonneg (cost_nonneg w hf.pos.le) hf.nonneg)
    (hf.levels_le hw a)

theorem partial_sum (a : A) (x : Site → A) (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), term w x (bracket w a f) n = total a f (cut a m x) := by
  have h (n) : term w x (bracket w a f) n =
      layer a (total a f) n ((around 0 n).restrict x) := by
    rw [term,hf.bracket_apply hw,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ w.pos.ne')]
  induction m with
  | zero => rw [Finset.sum_range_one,h,layer]; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,h,layer]
    change total a f (cut a m x) + (total a f (cut a (m+1) x) -
      total a f (cut a m (cut a (m+1) x))) = _
    rw [cut_cut a x (Nat.le_succ m),add_sub_cancel]

omit [Fintype A] in
theorem cut_limit (a : A) (x : Site → A) :
    Tendsto (fun m => total a f (cut a m x)) atTop (𝓝 (total a f x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr w.pos.le) w.decay).mul_const (cost w r * C))
  rw [zero_mul] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
    ((tendsto_add_atTop_iff_nat 1).mpr h)
  rw [Real.dist_eq,inv_pow,le_inv_mul_iff₀ (pow_pos w.pos _)]
  exact hf.cut_diff hw a m x

theorem read_bracket (a : A) (x : Site → A) :
    read w x (bracket w a f) = ∑' i : Site, change a f i x := by
  apply tendsto_nhds_unique ((term_summable w x (bracket w a f)).hasSum.tendsto_sum_nat)
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (hf.cut_limit hw a x).congr fun m => (hf.partial_sum hw a x m).symm

end Decay
end UniqueCFT.Report.Projection
end
