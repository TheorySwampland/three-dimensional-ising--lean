module

public import UniqueCFT.Analysis.Rigidity.Velocity.SharedShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Uniform affine velocities on arbitrary subsets of small balls
with a common transverse direction at the noncritical points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C k a δ ε : ℝ} {T S : Set E} {x : E}

theorem shared_subset (ht : T ⊆ S) :
    shared F C k a S x ⊆ shared F C k a T x :=
  fun _ hb => ⟨hb.1,fun _ hy => hb.2 _ (ht hy)⟩

variable [FiniteDimensional ℝ E]

theorem shared_local (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R, ∀ r ∈ Ioc (0:ℝ) R,
      ∃ k ∈ Icc (1:ℝ) C, (shared F C k (ε*r) (closedBall x r) x).Nonempty := by
  obtain ⟨C,hC,h⟩ := shared_exists hF hz hn hε
  obtain ⟨R,hR,h'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨C,hC,R,hR,fun x hx r hr => h' (x := (x,r)) ?_ hr.1⟩
  rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hr.1]
  exact max_le (mem_closedBall_zero_iff.mp hx) hr.2

theorem inward_speed (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hd : 0 < δ) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ x ∈ closedBall (0:E) R, ∀ r ∈ Ioc (0:ℝ) R,
      ∀ S ⊆ closedBall x r, (∀ y ∈ S, r ≤ ‖y‖) →
      (∃ w, Slope.Inward F S δ w) → Chain.Speed S F C := by
  let ε := δ/(2*(δ+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C,hC,R,hR,h⟩ := shared_local hF hz hn hε
  refine ⟨C+1,by linarith only [hC],R,hR,?_⟩
  rintro x hx r hr S hs hy ⟨w,hw⟩
  obtain ⟨k,hk,hb⟩ := h x hx r hr
  refine shared_speed (hb.mono (shared_subset hs)) hk.1 (mul_nonneg hε.le hr.1.le) hd hw ?_
  intro y hys
  have he : ε*r+ε*r/δ = r/2 := by
    dsimp [ε]
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right (hy y hys) (by norm_num)

end UniqueCFT.Rigidity.Velocity
end
