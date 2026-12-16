module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveVectorFinalize
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveVectorMotion
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveInitial
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectField

/-! Uniform pointwise velocities for an arbitrary analytic map
on a finite-dimensional real inner product space. No dimension
bound on the singular set or on its normal directions is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E}

theorem vector_field (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (η ε : ℝ) (hη : η ∈ Ioo (0:ℝ) 1) (he : 0 < ε) :
    ∃ D > (0:ℝ), ∃ R > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) R,
      ∃ U : E → E, ∀ x ∈ closedBall 0 r, 0 < ‖f x‖ →
      ‖U x‖ ≤ 1 ∧ (‖x‖ = r → 0 < ⟪x,U x⟫) ∧
      ‖fderiv ℝ f x (U x)‖ ≤ D*‖f x‖^(1-η) ∧
      (-Real.log (‖f x‖^2))/2*‖f x‖^2 ≤ fderiv ℝ (fun z => ‖f z‖^2) x (U x) ∧
      ∀ y ∈ closedBall 0 r, 0 < ‖f y‖ →
        -(ε * min (-Real.log (‖f x‖^2)) (-Real.log (‖f y‖^2))) * ‖y-x‖^2 ≤ ⟪y-x,U y-U x⟫ := by
  obtain ⟨hF,B,hB,R,hR,hb⟩ := square_data hf hz
  obtain ⟨C,hC,D,hD,ρ,hρ,h⟩ := vector_motion hf hz hη.1
  obtain ⟨q,hq,δ,hd,hr⟩ := h.allocate hC hD (Nat.succ_pos (Module.finrank ℝ E))
  apply vector_finalize hC hη.1.le hB hR hb
  exact Pass.field (vectorTerminal f C η) hq hd le_rfl hF (by simp [hz])
    (fun _ => sq_nonneg _) hC he hρ (fun r h' n => hr n r h') fun x _ v hv =>
      ((vectorTerminal_iff f C η x v).mp hv).1

end UniqueCFT.Rigidity.Velocity.Grove
end
