module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPrefix
public import UniqueCFT.Analysis.Rigidity.Velocity.LogAnchor

/-! A bounded number of occupied sites admit one common Lipschitz
function of log radius. The assigned velocities on the chosen
sites approximate the corresponding radial increments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {ε : ℝ}

theorem log_sample (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (N : ℕ) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ℕ → E, ∀ s : Finset ℕ, s.card ≤ N →
      (∀ i ∈ s, p i ∈ closedBall 0 r) →
      ∃ (V : ℕ → E) (u : ℝ → ℝ), (∀ i ∈ s, V i ∈ body F C (p i)) ∧ Blend u C ε ∧
        ∀ q ∈ gaps s, ‖chord V q - Blend.ray u (chord p q)‖ ≤ 2*ε * ‖chord p q‖ := by
  obtain ⟨C,hC,r,hr,h⟩ := anchor_ball (ι := Fin (N+1)) hF hz hn hε 0
  refine ⟨C,hC,r,hr,?_⟩
  intro p s hs hp
  obtain ⟨e⟩ : Nonempty (↥s ↪ Fin (N+1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs.trans (Nat.le_succ N))
  let y : Fin (N+1) → closedBall (0:E) r :=
    Function.extend e (fun i => ⟨p i.val,hp i.val i.property⟩)
      (fun _ => ⟨0,mem_closedBall_self hr.le⟩)
  let a := fun j => (y j).val
  have ha (i : ℕ) (hi : i ∈ s) : a (e ⟨i,hi⟩) = p i := by
    unfold a y
    rw [e.injective.extend_apply]
  obtain ⟨W,u,hW,hu,hfit,_⟩ := h a fun j => (y j).property
  let V := fun i => if hi : i ∈ s then W (e ⟨i,hi⟩) else 0
  have hv (i : ℕ) (hi : i ∈ s) : W (e ⟨i,hi⟩) = V i := by
    simp only [V,dite_eq_left hi]
  refine ⟨V,u,fun i hi => ?_,hu,fun q hq => ?_⟩
  · rw [← hv i hi,← ha i hi]
    exact hW.vertex _
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
  have ht := hfit (e ⟨q.1,hi⟩) (e ⟨q.2,hj⟩)
  rw [ha,ha,hv,hv] at ht
  exact ht

end UniqueCFT.Rigidity.Velocity.Circuit
end
