module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveField

/-! Simultaneous analytic and power estimates on any bounded number
of occupied vertices in a finite tree. The constants and the radius of
the ball do not depend on the rest of the vertex set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric LogBound
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {η : ℝ}

theorem vector_sample (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hη : 0 < η) (N : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), ∀ {ι : Type} [Fintype ι] (p : ι → E),
      (∀ i, p i ∈ closedBall 0 R) → ∀ s : Finset ι, s.card ≤ N →
      ∃ V : ι → E, (∀ i ∈ s,
        (-Real.log (‖f (p i)‖^2) - C) * ‖f (p i)‖^2 ≤ fderiv ℝ (fun y => ‖f y‖^2) (p i) (V i) ∧
        ‖fderiv ℝ f (p i) (V i)‖ ≤ C * ‖f (p i)‖^(1-η) ∧
        ‖V i - frequency (p i) • p i‖ ≤ C * ‖p i‖) ∧
        ∀ i j, i ∈ s → j ∈ s →
          ‖V i - V j - frequency (p i - p j) • (p i - p j)‖ ≤ C * ‖p i - p j‖ := by
  obtain ⟨C,hC,R,hR,h⟩ := bounded_field (ι := Fin N) hf hz hη
  refine ⟨C,hC,R,hR,?_⟩
  intro ι _ p hp s hs
  obtain ⟨e⟩ : Nonempty (↥s ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let y : Fin N → closedBall (0:E) R :=
    Function.extend e (fun i => ⟨p i.val,hp i.val⟩) (fun _ => ⟨0,mem_closedBall_self hR.le⟩)
  let q := fun j => (y j).val
  have hq (i : ι) (hi : i ∈ s) : q (e ⟨i,hi⟩) = p i := by
    unfold q y
    rw [e.injective.extend_apply]
  obtain ⟨W,hW,hd⟩ := h q fun j => (y j).property
  let V := fun i => if hi : i ∈ s then W (e ⟨i,hi⟩) else 0
  have hv (i : ι) (hi : i ∈ s) : W (e ⟨i,hi⟩) = V i := by simp only [V,dite_eq_left hi]
  refine ⟨V,fun i hi => ?_,fun i j hi hj => ?_⟩
  · rw [← hv i hi, ← hq i hi]
    exact hW _
  rw [← hv i hi,← hv j hj,← hq i hi,← hq j hj]
  exact hd _ _

end UniqueCFT.Rigidity.Velocity.Grove
end
