module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveVectorTransfer
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveSquareData
import Mathlib.Tactic.Positivity

/-! The same projected field gives the lower estimate for the
scalar observable and the upper estimate for every component
of the analytic map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {η ε B C R : ℝ}

theorem vector_finalize (hC : 1 ≤ C) (hη : 0 ≤ η) (hB : 0 < B) (hR : 0 < R)
    (hb : ∀ x ∈ closedBall 0 R, DifferentiableAt ℝ f x ∧ ‖f x‖ ≤ 1 ∧ ‖fderiv ℝ f x‖ ≤ B)
    (h : ∃ M > (0:ℝ), ∃ ρ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ρ,
      ∃ U : E → E, ∀ x ∈ closedBall 0 r, 0 < ‖f x‖^2 →
      ‖U x‖ ≤ 1 ∧ (‖x‖ = r → 0 < ⟪x,U x⟫) ∧
      (∃ V : E, (∀ h ∈ vectorTerminal f C η x, 0 ≤ ⟪h.1,V⟫+h.2) ∧ ‖U x-V‖ ≤ M*‖f x‖^2) ∧
      (-Real.log (‖f x‖^2))/2*‖f x‖^2 ≤ fderiv ℝ (fun z => ‖f z‖^2) x (U x) ∧
      ∀ y ∈ closedBall 0 r, 0 < ‖f y‖^2 →
        -(ε * min (-Real.log (‖f x‖^2)) (-Real.log (‖f y‖^2))) * ‖y-x‖^2 ≤ ⟪y-x,U y-U x⟫) :
    ∃ D > (0:ℝ), ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R,
      ∃ U : E → E, ∀ x ∈ closedBall 0 r, 0 < ‖f x‖ →
      ‖U x‖ ≤ 1 ∧ (‖x‖ = r → 0 < ⟪x,U x⟫) ∧
      ‖fderiv ℝ f x (U x)‖ ≤ D*‖f x‖^(1-η) ∧
      (-Real.log (‖f x‖^2))/2*‖f x‖^2 ≤ fderiv ℝ (fun z => ‖f z‖^2) x (U x) ∧
      ∀ y ∈ closedBall 0 r, 0 < ‖f y‖ →
        -(ε * min (-Real.log (‖f x‖^2)) (-Real.log (‖f y‖^2))) * ‖y-x‖^2 ≤ ⟪y-x,U y-U x⟫ := by
  obtain ⟨M,hM,ρ,hρ,h⟩ := h
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C+2*B*M,by positivity,min R ρ,lt_min hR hρ,fun r hr => ?_⟩
  obtain ⟨U,hU⟩ := h r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩
  refine ⟨U,fun x hx hp => ?_⟩
  obtain ⟨h₁,h₂,⟨V,hV,hd⟩,h₃,h₄⟩ := hU x hx (pow_pos hp 2)
  obtain ⟨hf,hf',hf''⟩ := hb x (closedBall_subset_closedBall (hr.2.trans (min_le_left _ _)) hx)
  obtain ⟨hu,hv⟩ := (vectorTerminal_iff _ _ _ _ _).mp hV
  exact ⟨h₁,h₂,(vector_transfer hf hf' hf'' hM.le hη hd hu hv).2,
    h₃,fun _ hy hp => h₄ _ hy (pow_pos hp 2)⟩

end UniqueCFT.Rigidity.Velocity.Grove
end
