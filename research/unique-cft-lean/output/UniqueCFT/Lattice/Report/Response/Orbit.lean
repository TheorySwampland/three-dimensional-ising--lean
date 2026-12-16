module

public import UniqueCFT.Lattice.Report.Response.Orbit.Limit
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! The two-orbit criterion can always be posed with an interior
normalization probe and arbitrarily large integer block ratios.
The convergence of the letter orbits remains a separate input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTInfra.Foundation QFTModel.Ising3D

theorem exists_interior_test :
    ∃ p : NormalizationTest, ∃ r : ℝ, r < 1/2 ∧ tsupport ⇑p.test ⊆ Metric.closedBall 0 r := by
  let b : ContDiffBump (0 : Point 2) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let f : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hf : f ≠ 0 := by
    intro h
    have hx : b 0 = 0 := congrArg (fun g : RealTest => g 0) h
    exact zero_ne_one (hx.symm.trans (b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)))
  refine ⟨⟨f,b.nonneg',hf⟩,1/4,by norm_num,?_⟩
  change tsupport ⇑b ⊆ Metric.closedBall 0 (1/4)
  rw [b.tsupport_eq]

theorem exists_large_incommensurable (N : ℕ) :
    ∃ n m : ℕ, N ≤ n ∧ N ≤ m ∧ 1 < n ∧ 1 < m ∧ Irrational (Real.log n / Real.log m) := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hu : Tendsto (fun k : ℕ => (3:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨k,hk,h₁,h₂,h₃,h₄⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually_ge_atTop N).and ((hu.eventually_ge_atTop N).and
      ((ht.eventually (eventually_gt_atTop 1)).and (hu.eventually (eventually_gt_atTop 1)))))).exists
  refine ⟨2^k,3^k,h₁,h₂,h₃,h₄,?_⟩
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,Real.log_pow,Real.log_pow,
    mul_div_mul_left _ _ (by positivity : (k:ℝ) ≠ 0)]
  exact irrational_log_two_div_log_three

end UniqueCFT.Report
end
