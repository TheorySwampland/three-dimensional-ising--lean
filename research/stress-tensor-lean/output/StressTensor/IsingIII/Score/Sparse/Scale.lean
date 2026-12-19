module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-! Choose a slowly growing group length. For each fixed length the
square-root number of trials fits in a shrinking physical neighborhood
and makes the probability of failure smaller than the fourth mesh power.
The largest admissible length therefore diverges. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter
open scoped Topology

private def groupCount (a : ℝ) : ℕ := ⌈√(a⁻¹)⌉₊

private theorem groupCount_top : Tendsto groupCount (𝓝[>] (0 : ℝ)) atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero)

private theorem mesh_count :
    Tendsto (fun a => a * (groupCount a : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun a => √a + a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_add] using ht.sqrt.add ht
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_nonneg (show 0 < a from ha).le (Nat.cast_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp : 0 < a := ha
  have he : a * √(a⁻¹) = √a := by
    rw [Real.sqrt_inv]
    simpa only [Real.mul_self_sqrt hp.le] using
      mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hp).ne' (√a)
  have hb : (groupCount a : ℝ) ≤ √(a⁻¹) + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  exact (mul_le_mul_of_nonneg_left hb hp.le).trans_eq (by rw [mul_add, he, mul_one])

private theorem fixed_width (k : ℕ) :
    Tendsto (fun a => a * ((4 * (k * groupCount a + 1) : ℕ) : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := ((mesh_count.const_mul (k : ℝ)).add ht).const_mul 4
  simp only [mul_zero, add_zero] at he
  refine he.congr' (.of_forall fun a => ?_)
  push_cast
  ring

private theorem fixed_failure {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), r ^ groupCount a ≤ a ^ 4 := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 8 hr hr').comp groupCount_top
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds zero_lt_one)] with a ha he
  have hp : 0 < a := ha
  have hn : (a ^ 4)⁻¹ ≤ (groupCount a : ℝ) ^ 8 := by
    calc
      _ = (√(a⁻¹)) ^ 8 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt (inv_pos.mpr hp).le, inv_pow]
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) _
  have hb : (a ^ 4)⁻¹ * r ^ groupCount a ≤ 1 :=
    (mul_le_mul_of_nonneg_right hn (pow_nonneg hr _)).trans he.le
  simpa only [mul_one] using (inv_mul_le_iff₀ (pow_pos hp 4)).mp hb

/-- Group length and trial count at all positive meshes. The length is
positive even outside the eventual regime. -/
theorem exists_scale (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ k n : ℝ → ℕ, (∀ a, 0 < k a) ∧ Tendsto k (𝓝[>] (0 : ℝ)) atTop ∧
      Tendsto (fun a => a * ((4 * (k a * n a + 1) : ℕ) : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), (1 - p ^ (6 * k a)) ^ (n a) ≤ a ^ 4 := by
  classical
  let good (a : ℝ) (j : ℕ) : Prop :=
    a * ((4 * (j * groupCount a + 1) : ℕ) : ℝ) ≤ (j : ℝ)⁻¹ ∧
      (1 - p ^ (6 * j)) ^ groupCount a ≤ a ^ 4
  have hg (j : ℕ) (hj : 0 < j) :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), j ≤ groupCount a ∧ good a j := by
    have h₁ : 0 < (j : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hj)
    have h₂ : 0 ≤ 1 - p ^ (6 * j) := sub_nonneg.mpr (pow_le_one₀ hp.le hp'.le)
    have h₃ : 1 - p ^ (6 * j) < 1 := sub_lt_self _ (pow_pos hp _)
    filter_upwards [tendsto_atTop.mp groupCount_top j,
      (fixed_width j).eventually (gt_mem_nhds h₁), fixed_failure h₂ h₃] with a ha hb hc
    exact ⟨ha, hb.le, hc⟩
  let k (a : ℝ) := max 1 (Nat.findGreatest (good a) (groupCount a))
  have ht : Tendsto k (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [hg (j + 1) (Nat.succ_pos _)] with a ha
    exact (Nat.le_succ j).trans ((Nat.le_findGreatest ha.1 ha.2).trans (le_max_right _ _))
  have hs : ∀ᶠ a in 𝓝[>] (0 : ℝ), good a (k a) := by
    filter_upwards [hg 1 one_pos] with a ha
    unfold k
    rw [max_eq_right (Nat.le_findGreatest ha.1 ha.2)]
    exact Nat.findGreatest_spec ha.1 ha.2
  refine ⟨k, groupCount, fun _ => one_pos.trans_le (le_max_left _ _), ht, ?_,
    hs.mono fun _ h => h.2⟩
  have hu : Tendsto (fun a => (k a : ℝ)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  refine squeeze_zero' ?_ (hs.mono fun _ h => h.1) hu
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact mul_nonneg (show 0 < a from ha).le (Nat.cast_nonneg _)

end StressTensor.IsingIII.Score.Sparse
end
