module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleProfile
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniformity over all profiles of bounded size. A radius can be
arbitrarily small compared with all other radii, since the normalized
offsets of different groups are kept separate throughout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Filter Metric
open scoped Topology Classical

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] [Fintype J] {F : E → ℝ} {ε : ℝ}

theorem finite_scales (hs : Simultaneous (Concentric E I J))
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R,
      ∀ r : I → ℝ, (∀ i, r i ∈ Ioc (0:ℝ) R) →
      ∀ y : I → J → E, (∀ i j, y i j ∈ closedBall x (r i)) →
      ∃ u : E, ∀ i, ∃ k : ℝ, Center F C x (u,k) ∧
        ∀ j, Fitted F C ε (r i) x (y i j) (u,k) := by
  let := FiniteDimensional.proper ℝ (I → J → E)
  let P := fun C (z : E × (I → ℝ)) (q : I → J → E) =>
    (∀ i, 0 ≤ z.2 i) → jointFits F C ε z.1 z.2 q
  have hm : ∀ C D z q, C ≤ D → P C z q → P D z q :=
    fun _ _ _ _ h h' hr => (h' hr).mono h
  obtain ⟨C,hC,h⟩ := compact_parameter (a := (0:E × (I → ℝ)))
    (isCompact_closedBall 0 1) P hm (fun q _ => local_scales hs hF hz hn hε q)
  obtain ⟨R,hR,ht⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨C,hC,R,hR,fun x hx r hr y hy => ?_⟩
  have hz' : (x,r) ∈ closedBall (0:E × (I → ℝ)) R := by
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    refine max_le (mem_closedBall_zero_iff.mp hx)
      ((pi_norm_le_iff_of_nonneg hR.le).mpr fun i => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (hr i).1]
    exact (hr i).2
  let q := fun i j => (r i)⁻¹ • (y i j-x)
  have hq : q ∈ closedBall (0:I → J → E) 1 := by
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    unfold q
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (hr i).1.le),
      inv_mul_le_iff₀ (hr i).1,mul_one,← dist_eq_norm]
    exact mem_closedBall.mp (hy i j)
  obtain ⟨u,hf⟩ := ht hz' q hq (fun i => (hr i).1.le)
  refine ⟨u,fun i => ?_⟩
  obtain ⟨k,hk,hh⟩ := hf i
  refine ⟨k,hk,fun j => ?_⟩
  simpa only [q,smul_inv_smul₀ (hr i).1.ne',add_sub_cancel] using hh j

end UniqueCFT.Rigidity.Velocity.Ball
end
