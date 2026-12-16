module

public import UniqueCFT.Lattice.Report.Polymer.Embedding
import Mathlib.Tactic.Positivity

/-! The real weight restriction and radial realization are compact.
Composing them does not change any layer or reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D Set Filter Metric
open Radial (Weight)
open scoped Classical Topology ENNReal

variable {A : Type} {r s : ℝ} [Fact (1 < r)]

section Real

variable [Fact (1 < s)]

def restrict (h : r ≤ s) : RealSpace A s →L[ℝ] RealSpace A r :=
  LinearMap.mkContinuous
    ({ toFun := fun z : RealSpace A s =>
        ((self z).smaller (zero_le_one.trans (Space.lower r)) h).realLift
       map_add' := fun z v => ext fun x => (read s x).map_add z v
       map_smul' := fun c z => ext fun x => by
         rw [RingHom.id_apply,(read r x).map_smul c _]
         exact (read s x).map_smul c z } : RealSpace A s →ₗ[ℝ] RealSpace A r)
    1 (fun z => by
      rw [one_mul]
      exact ((self z).smaller (zero_le_one.trans (Space.lower r)) h).norm_realLift)

@[simp] theorem read_restrict (h : r ≤ s) (z : RealSpace A s) (x : Site → A) :
    read r x (restrict h z) = read s x z := rfl

theorem restrict_injective (h : r ≤ s) : Function.Injective (restrict (A := A) h) :=
  fun _ _ he => ext fun x => congrArg (read r x) he

theorem restrict_compact [Fintype A] (h : r < s) :
    IsCompactOperator (restrict (A := A) h.le) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact _ zero_lt_one).mpr
    ⟨_,compact h 1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closedBall,dist_zero_right] at hz
  exact (controlled z _).mpr hz

theorem embedding_restrict [Fintype A] (a : A) (w : Weight) (hw : w.value < r)
    (h : r ≤ s) (z : RealSpace A s) :
    embedding a w hw (restrict h z) = embedding a w (hw.trans_le h) z := by
  apply lp.ext
  funext k y
  rw [embedding_apply,embedding_apply]
  rfl

end Real

set_option synthInstance.maxHeartbeats 100000 in
theorem embedding_compact [Fintype A] (a : A) (w : Weight) (hw : w.value < r) :
    IsCompactOperator (embedding a w hw) := by
  let b := fun n : ℕ => 2*w.value*(w.value/r)^(n-1)
  have hp := w.pos
  have hr := hp.trans hw
  have hb : Tendsto b atTop (𝓝 0) := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp.le hr.le)
      ((div_lt_one hr).mpr hw)).comp (tendsto_sub_atTop_nat 1)).const_mul (2*w.value)
    rw [mul_zero] at ht
    exact ht
  refine (isCompactOperator_iff_image_closedBall_subset_compact _ zero_lt_one).mpr
    ⟨_,LpBox.compact hb,?_⟩
  rintro _ ⟨z,hz,rfl⟩ n
  rw [mem_closedBall,dist_zero_right] at hz
  change ‖row a w z n‖ ≤ b n
  cases n with
  | zero =>
    change _ ≤ 2*w.value*(w.value/r)^0
    rw [pow_zero,mul_one]
    exact (row_bound a w hw z 0).trans (mul_le_of_le_one_right (by positivity) hz)
  | succ n =>
    exact (row_succ a w z n).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hz)
        (pow_nonneg (div_nonneg hp.le hr.le) n))

end UniqueCFT.Report.Polymer.RealSpace
end
