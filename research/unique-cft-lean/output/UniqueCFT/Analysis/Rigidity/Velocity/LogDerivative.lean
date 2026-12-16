module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogInterior
public import UniqueCFT.Analysis.Rigidity.Velocity.LogFactors
public import UniqueCFT.Analysis.Rigidity.Velocity.LogDifferential
import Mathlib.Tactic.Linarith

/-! The logarithmic functional has at most logarithmic derivative
growth relative to the single analytic constraint. The bound is
uniform in the null weights and all positive constraint levels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.LogBound

open Set Metric Filter
open scoped Topology Classical

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : ι → E → ℝ) {r : ℝ}

theorem bounds (hr : 0 < r) (hf : ∀ i, AnalyticOnNhd ℝ (f i) (closedBall 0 r)) :
    AnalyticOnNhd ℝ (constraint f r) (box r) ∧
    (∀ z ∈ box r, 0 < constraint f r z → z ∈ interior (box r)) ∧
    (∀ z ∈ box r, 0 < constraint f r z →
      DifferentiableAt ℝ (constraint f r) z ∧ DifferentiableAt ℝ (value f) z) ∧
    ∃ B : ℝ, ∀ z ∈ box r, 0 < constraint f r z →
      ‖fderiv ℝ (value f) z‖ ≤ B*(1+|Real.log (constraint f r z)|) := by
  have ha := constraint_analytic f hf
  have hd (z) (hz : z ∈ box r) (hp : 0 < constraint f r z) :=
    log_derivative f (fun i => (hf i _ hz.1).differentiableAt) (inside f hr hz hp).2.1 z.2
  refine ⟨ha,fun _ hz hp => (inside f hr hz hp).1,fun z hz hp =>
    ⟨(ha _ hz).differentiableAt,(hd z hz hp).1⟩,?_⟩
  obtain ⟨C,_,hc⟩ := log_factors (isCompact_closedBall (0:E) r)
    (f := f) (fun i => (hf i).continuousOn) r
  refine ⟨2*r + Fintype.card ι * C,fun z hz hp => ?_⟩
  obtain ⟨_,_,hb,hs⟩ := inside f hr hz hp
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc _ hz.1 _ hp hb i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  refine (hd z hz hp).2.trans ((add_le_add hs hsum).trans ?_)
  rw [add_mul,mul_assoc (Fintype.card ι : ℝ)]
  exact add_le_add (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (abs_nonneg _))) le_rfl

end UniqueCFT.Rigidity.Velocity.LogBound
end
