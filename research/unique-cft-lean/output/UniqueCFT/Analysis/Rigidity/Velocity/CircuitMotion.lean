module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitConclude
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThresholdCriterion
public import UniqueCFT.Analysis.Rigidity.Velocity.IncrementSpeed
public import UniqueCFT.Analysis.Rigidity.Chain.MildSpeed

/-! The packet decomposition only depends on the ambient dimension.
The resulting analytic motion works with the true scalar observable
on each local center space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

theorem Criterion.analytic_motion
    (h : ∀ d : ℕ, Criterion (EuclideanSpace ℝ (Fin d))) : Chain.AnalyticMotion := by
  intro d F hF hz hn
  obtain ⟨C,hC,r,hr,he⟩ := (h d).speed hF hz hn
  exact ⟨C,zero_lt_one.trans_le hC,r,hr,Increment.to_mild he⟩

theorem ThresholdCurrent.analytic_motion
    (h : ∀ d : ℕ, ThresholdCurrent (EuclideanSpace ℝ (Fin d))) : Chain.AnalyticMotion :=
  Criterion.analytic_motion fun d => (h d).criterion

theorem PrefixCurrent.analytic_motion
    (h : ∀ d : ℕ, PrefixCurrent (EuclideanSpace ℝ (Fin d))) : Chain.AnalyticMotion :=
  Criterion.analytic_motion fun d => (h d).criterion

end UniqueCFT.Rigidity.Velocity.Circuit
end
