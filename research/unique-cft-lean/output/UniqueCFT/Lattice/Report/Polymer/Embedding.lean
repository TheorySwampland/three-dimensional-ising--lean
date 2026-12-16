module

public import UniqueCFT.Lattice.Report.Polymer.Real
public import UniqueCFT.Lattice.Report.Polymer.Change
public import UniqueCFT.Lattice.Report.Radial.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rooted polymer norm controls all radial layers at any
smaller exponential weight. Evaluation recovers the original function,
so the resulting map is injective. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D Set Filter Metric
open Radial (Weight cut pin layer)
open scoped Classical Topology ENNReal

variable {A : Type} {r : ℝ} [Fact (1 < r)] (a : A) (w : Weight)
    (hw : w.value < r) (z : RealSpace A r)

theorem cut_estimate (m : ℕ) (x : Site → A) :
    |read r x z - read r (cut a m x) z| ≤ 2*‖z‖*(1/r)^m := by
  have h := (self z).cut_estimate Fact.out a m x
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

theorem cut_limit (x : Site → A) :
    Tendsto (fun m => read r (cut a m x) z) atTop (𝓝 (read r x z)) := by
  have hr : 1 < r := Fact.out
  have hp := zero_lt_one.trans hr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ 1/r) ((div_lt_one hp).mpr hr)).const_mul (2*‖z‖)
  rw [mul_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) ht
  rw [Real.dist_eq,abs_sub_comm]
  exact cut_estimate a z m x

def row (m : ℕ) (y : Radial.Table A m) : ℝ :=
  w.value^m * layer a (fun x => read r x z) m y

variable [Fintype A]

theorem row_succ (m : ℕ) :
    ‖row a w z (m+1)‖ ≤ 2*w.value*‖z‖*(w.value/r)^m := by
  have hp := w.pos
  have hr := zero_lt_one.trans_le (Space.lower r)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro y
  rw [row,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hp _),layer]
  refine (mul_le_mul_of_nonneg_left (cut_estimate a z m (pin a (m+1) y))
    (pow_nonneg hp.le _)).trans_eq ?_
  rw [pow_succ,div_pow,div_pow,one_pow]
  ring

include hw in
theorem row_bound (m : ℕ) : ‖row a w z m‖ ≤ 2*w.value*‖z‖ := by
  have hp := w.pos
  cases m with
  | zero =>
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro y
    rw [row,pow_zero,one_mul,layer]
    exact (read_le _ _).trans (le_mul_of_one_le_left (norm_nonneg _)
      (by linarith only [w.lo]))
  | succ m =>
    exact (row_succ a w z _).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (div_nonneg hp.le (hp.trans hw).le)
        (div_le_one_of_le₀ hw.le (hp.trans hw).le)))

def radial (hw : w.value < r) (z : RealSpace A r) : Radial.Space A :=
  ⟨row a w z,memℓp_infty ⟨_,Set.forall_mem_range.mpr (row_bound a w hw z)⟩⟩

set_option synthInstance.maxHeartbeats 100000 in
def embedding (hw : w.value < r) : RealSpace A r →L[ℝ] Radial.Space A :=
  LinearMap.mkContinuous
    { toFun := radial a w hw
      map_add' := by
        intro u v
        apply lp.ext
        funext n y
        change row a w (u+v) n y = row a w u n y + row a w v n y
        cases n <;> simp only [row,layer,map_add,add_sub_add_comm,mul_add]
      map_smul' := by
        intro c u
        apply lp.ext
        funext n y
        change row a w (c • u) n y = c * row a w u n y
        cases n <;> simp only [row,layer,map_smul,smul_eq_mul,← mul_sub,mul_left_comm _ c] }
    (2*w.value) (fun u => lp.norm_le_of_forall_le
      (mul_nonneg (mul_nonneg zero_le_two w.pos.le) (norm_nonneg _)) (row_bound a w hw u))

include hw

theorem embedding_apply (n : ℕ) (y : Radial.Table A n) :
    embedding a w hw z n y = w.value^n * layer a (fun x => read r x z) n y := rfl

theorem term_embedding (x : Site → A) (n : ℕ) :
    Radial.term w x (embedding a w hw z) n =
      layer a (fun y => read r y z) n ((around 0 n).restrict x) := by
  rw [Radial.term,embedding_apply,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ w.pos.ne')]

theorem partial_embedding (x : Site → A) (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), Radial.term w x (embedding a w hw z) n =
      read r (cut a m x) z := by
  induction m with
  | zero => rw [Finset.sum_range_one,term_embedding,layer]; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,term_embedding,layer]
    change read r (cut a m x) z + (read r (cut a (m+1) x) z -
      read r (cut a m (cut a (m+1) x)) z) = _
    rw [Radial.cut_cut a x (Nat.le_succ m),add_sub_cancel]

@[simp] theorem radial_read (x : Site → A) :
    Radial.read w x (embedding a w hw z) = read r x z := by
  apply tendsto_nhds_unique ((Radial.term_summable w x (embedding a w hw z)).hasSum.tendsto_sum_nat)
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (cut_limit a z x).congr fun m => (partial_embedding a w hw z x m).symm

theorem read_embedding (x : Site → A) :
    Radial.read w x (embedding a w hw z) = (Space.read r x (embed z)).re :=
  radial_read a w hw z x

theorem embedding_injective : Function.Injective (embedding a w hw) := by
  intro u v he
  exact ext (fun x => by rw [← radial_read a w hw,← radial_read a w hw v,he])

end UniqueCFT.Report.Polymer.RealSpace
end
