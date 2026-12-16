module

public import UniqueCFT.Analysis.ConcaveArm.Thin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summation of endpoint errors

The loss from a shell of width s is bounded by ω(Cs)/s. After
multiplication by the smallest angle, the geometric factor is summable.
The modulus need only tend to zero. No Dini estimate is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.ConcaveArm

open Filter Set
open scoped Topology

variable {ι : Type*} {l : Filter ι} {β : ι → ℝ} {J : ι → Finset ℕ}
    {F : ℝ → ℝ} {c C R : ℝ}

private theorem rescaled_pos (hb : Tendsto β l (𝓝[>] 0)) (hC : 0 < C) (n : ℕ) :
    Tendsto (fun i => C * (2^n * β i)) l (𝓝[>] 0) := by
  obtain ⟨ht, hp⟩ := tendsto_nhdsWithin_iff.mp hb
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero] using ((ht.const_mul ((2:ℝ)^n)).const_mul C)
  · filter_upwards [hp] with i hi
    exact mul_pos hC (mul_pos (by positivity) hi)

/-- The admissible shell set may vary arbitrarily with the smallest angle.
In particular one may stop before the first macroscopic shell. -/
theorem tendsto_shell_cost (hf : ConcaveOn ℝ (Ici 0) F)
    (hc : HasDerivWithinAt F c (Ici 0) 0) (hC : 0 < C) (hR : 0 < R)
    (hb : Tendsto β l (𝓝[>] 0))
    (hJ : ∀ᶠ i in l, ∀ j ∈ J i, 2^j * β i ≤ R) :
    Tendsto (fun i => β i * ∑ j ∈ J i,
      modulus F c (C * (2^j * β i)) / (2^j * β i)) l (𝓝 0) := by
  let A := modulus F c (C*R)
  have hA : 0 ≤ A := modulus_nonneg hf hc (mul_pos hC hR)
  let g := fun i (j : ℕ) => (1/2:ℝ)^j * modulus F c (C * (2^j * β i))
  let f := fun i j => if j ∈ J i then g i j else 0
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_right A
  have hp : ∀ᶠ i in l, 0 < β i := hb.eventually self_mem_nhdsWithin
  have hn (i : ι) (hi : 0 < β i) (j : ℕ) : 0 ≤ g i j :=
    mul_nonneg (by positivity) (modulus_nonneg hf hc (by positivity))
  have ht (j : ℕ) : Tendsto (fun i => f i j) l (𝓝 0) := by
    have hg : Tendsto (fun i => g i j) l (𝓝 0) := by
      simpa only [g, Function.comp_def, mul_zero] using
        ((modulus_tendsto hc).comp (rescaled_pos hb hC j)).const_mul ((1/2:ℝ)^j)
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [hp] with i hi
      exact ite_nonneg (hn i hi j) le_rfl
    · filter_upwards [hp] with i hi
      unfold f
      split
      · exact le_rfl
      · exact hn i hi j
  have hbound : ∀ᶠ i in l, ∀ j, ‖f i j‖ ≤ (1/2:ℝ)^j * A := by
    filter_upwards [hJ, hp] with i h hi
    intro j
    by_cases hj : j ∈ J i
    · simp only [f, ite_eq_left hj, Real.norm_of_nonneg (hn i hi j)]
      exact mul_le_mul_of_nonneg_left
        (modulus_monotone hf c (show 0 < C * (2^j * β i) by positivity)
          (mul_pos hC hR) (mul_le_mul_of_nonneg_left (h j hj) hC.le)) (by positivity)
    · simp only [f, ite_eq_right hj, norm_zero]
      exact mul_nonneg (by positivity) hA
  have hall := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0:ℝ)) hs ht hbound
  rw [tsum_zero] at hall
  apply hall.congr'
  filter_upwards [hp] with i hi
  rw [tsum_eq_sum (s := J i) (fun j hj => ite_eq_right hj), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [ite_eq_left hj, g, one_div, inv_pow]
  field_simp

end UniqueCFT.ConcaveArm
end
