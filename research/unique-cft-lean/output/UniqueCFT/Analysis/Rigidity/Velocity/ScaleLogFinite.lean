module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleLogProfile
public import UniqueCFT.Analysis.Rigidity.Velocity.Fixed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A fixed number of balls of arbitrary relative sizes and samples
in each of them, all with the same central velocity. Both ordering
errors are uniform in the choice of radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Filter Metric
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {ε : ℝ}

theorem finite_log_scales (I J : Type*) [Fintype I] [Fintype J]
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R,
      ∀ r : I → ℝ, (∀ i, r i ∈ Ioc (0:ℝ) R) →
      ∀ y : I → J → E, (∀ i j, y i j ∈ closedBall x (r i)) →
      ∃ u : E, ∃ k : I → ℝ, (∀ i, Center F C x (u,k i) ∧
        ∀ j, Fitted F C ε (r i) x (y i j) (u,k i)) ∧
        ∀ i j, k i ≤ k j + ε + ε * max (Real.log (r j) - Real.log (r i)) 0 := by
  let := FiniteDimensional.proper ℝ (LogProfile E I J)
  have hs := simultaneous (sign_select (LogCloud E I J × ℝ))
  let P := fun C (z : E × (I → ℝ)) (q : LogProfile E I J) =>
    (∀ i, 0 < z.2 i) → fractions z.2 = q.2 →
    logFits F C ε z.1 z.2 (fun i j => z.1 + z.2 i • q.1 i j)
  have hm : ∀ C D z q, C ≤ D → P C z q → P D z q :=
    fun _ _ _ _ h h' hr ht => (h' hr ht).mono h
  obtain ⟨C,hC,h⟩ := compact_parameter (a := (0:E × (I → ℝ)))
    (isCompact_closedBall 0 1) P hm (fun q _ => local_log_scales hs hF hz hn hε q)
  obtain ⟨R,hR,ht⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨C,hC,R,hR,fun x hx r hr y hy => ?_⟩
  have hz' : (x,r) ∈ closedBall (0:E × (I → ℝ)) R := by
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    refine max_le (mem_closedBall_zero_iff.mp hx)
      ((pi_norm_le_iff_of_nonneg hR.le).mpr fun i => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (hr i).1]
    exact (hr i).2
  let q := fun i j => (r i)⁻¹ • (y i j-x)
  have hq : (q,fractions r) ∈ closedBall (0:LogProfile E I J) 1 := by
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    refine max_le ?_ ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_)
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      unfold q
      rw [norm_smul_of_nonneg (inv_nonneg.mpr (hr i).1.le),
        inv_mul_le_iff₀ (hr i).1,mul_one,← dist_eq_norm]
      exact mem_closedBall.mp (hy i j)
    have h := scaleRatio_mem (hr a.1).1.le (hr a.2).1.le
    change ‖scaleRatio (r a.1) (r a.2)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  obtain ⟨u,k,hf,hl⟩ := ht hz' _ hq (fun i => (hr i).1) rfl
  refine ⟨u,k,fun i => ⟨(hf i).1,fun j => ?_⟩,hl⟩
  simpa only [q,smul_inv_smul₀ (hr i).1.ne',add_sub_cancel] using (hf i).2 j

end UniqueCFT.Rigidity.Velocity.Ball
end
