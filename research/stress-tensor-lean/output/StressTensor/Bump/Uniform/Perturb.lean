module

public import StressTensor.Bump.Uniform.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! For a common compact support, controlling one more derivative at
each step gives convergence in every weighted Schwartz seminorm. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : Set (Point 2)} {tf : Bool}

def perturb (hK : IsCompact K) (u : ↥(carrier K tf)) {H : Window}
    (h : Test K tf H) (a : ℝ) : ↥(carrier K tf) :=
  ((read_test hK u).sub h (-a)).pack

theorem perturb_entry (hK : IsCompact K) (u : ↥(carrier K tf)) {H : Window}
    (h : Test K tf H) (a : ℝ) (i j : Fin 3) :
    (perturb hK u h a).val i j - u.val i j = a • h.pack.val i j := by
  ext x
  change u.val i j x - (-a) * H x i j - u.val i j x = a * H x i j
  rw [neg_mul, sub_neg_eq_add, add_sub_cancel_left]

theorem tendsto_perturb (hK : IsCompact K) (u : ↥(carrier K tf))
    {H : ℕ → Window} (h : ∀ n, Test K tf (H n)) {a b : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, Jets (H n) n (b n))
    (hs : ∀ n, a n * b n ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => perturb hK u (h n) (a n)) atTop (𝓝 u) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Point 2)
  let S := max R 1
  have hS : 0 ≤ S := zero_le_one.trans (le_max_right _ _)
  refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => ?_)
  rw [(schwartz_withSeminorms ℝ (Point 2) ℝ).tendsto_nhds]
  rintro ⟨k, m⟩ ε hε
  have ht : Tendsto (fun n : ℕ => S^k * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (S^k)
  filter_upwards [eventually_ge_atTop m, ht.eventually (gt_mem_nhds hε)] with n hn he
  change SchwartzMap.seminorm ℝ k m ((perturb hK u (h n) (a n)).val i j - u.val i j) < ε
  rw [perturb_entry]
  have hnn : 0 ≤ S^k * (1 / ((n : ℝ) + 1)) := by positivity
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k m _ hnn ?_) he
  intro x
  let f : Point 2 → ℝ := fun y => H n y i j
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (a n • f) x‖ ≤ _
  have hf : ContDiffAt ℝ m f x := ((h n).smooth.2.2 i j).contDiffAt.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply hf, norm_smul, Real.norm_of_nonneg (ha n)]
  by_cases hx : x ∈ K
  · have hx' : ‖x‖ ≤ S := by
      have hx' := Metric.mem_closedBall.mp (hR hx)
      rw [dist_zero_right] at hx'
      exact hx'.trans (le_max_left _ _)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx' _)
      ((mul_le_mul_of_nonneg_left (hb n i j m hn x) (ha n)).trans (hs n))
      (mul_nonneg (ha n) (norm_nonneg _)) (pow_nonneg hS _)
  · have hz : iteratedFDeriv ℝ m f x = 0 := by
      by_contra hne
      exact hx ((h n).support (Mollifier.entry_support (H n) i j
        (support_iteratedFDeriv_subset (𝕜 := ℝ) m hne)))
    rw [hz, norm_zero, mul_zero, mul_zero]
    exact hnn

end StressTensor.Bump.Uniform
end
