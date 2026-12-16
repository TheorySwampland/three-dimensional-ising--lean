module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPrefix
public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedAngles

/-! Keep both sides of the rate comparison on the occupied gaps,
including the weighted comparison at unequal scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {ε : ℝ}

omit [FiniteDimensional ℝ E] in
theorem gap_cost_nonneg {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} (p : ℕ → E) :
    0 ≤ cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem sample_full (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (N : ℕ) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ℕ → E, ∀ s : Finset ℕ, s.card ≤ N →
      (∀ i ∈ s, p i ∈ closedBall 0 r) →
      ∃ V : ℕ → E, (∀ i ∈ s, V i ∈ body F C (p i)) ∧
        (∀ q ∈ gaps s, rate (chord p q) (chord V q) ∈ Icc (1:ℝ) C ∧
          ‖chord V q - rate (chord p q) (chord V q) • chord p q‖ ≤ ε * ‖chord p q‖) ∧
        ∀ a ∈ gaps s, ∀ b ∈ gaps s, comparable ε 1 ‖chord p a‖ ‖chord p b‖
          (rate (chord p a) (chord V a)) (rate (chord p b) (chord V b)) := by
  obtain ⟨C,hC,r,hr,h⟩ := ordered_ball (ι := Fin N) hF hz hn hε zero_lt_one
  refine ⟨C,hC,r,hr,?_⟩
  intro p s hs hp
  obtain ⟨e⟩ : Nonempty (↥s ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let y : Fin N → closedBall (0:E) r :=
    Function.extend e (fun i => ⟨p i.val,hp i.val i.property⟩)
      (fun _ => ⟨0,mem_closedBall_self hr.le⟩)
  let u := fun j => (y j).val
  have hu (i : ℕ) (hi : i ∈ s) : u (e ⟨i,hi⟩) = p i := by
    unfold u y
    rw [e.injective.extend_apply]
  obtain ⟨W,hW,hord⟩ := h u fun j => (y j).property
  let V := fun i => if hi : i ∈ s then W (e ⟨i,hi⟩) else 0
  have hv (i : ℕ) (hi : i ∈ s) : W (e ⟨i,hi⟩) = V i := by
    simp only [V,dite_eq_left hi]
  have hg (a : ℕ × ℕ) (ha : a ∈ gaps s) :
      ∃ z : Fin N × Fin N, chord u z = chord p a ∧ chord W z = chord V a := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
    exact ⟨(e ⟨a.1,hi⟩,e ⟨a.2,hj⟩),congrArg₂ (· - ·) (hu _ hj) (hu _ hi),
      congrArg₂ (· - ·) (hv _ hj) (hv _ hi)⟩
  refine ⟨V,fun i hi => ?_,fun a ha => ?_,fun a ha b hb => ?_⟩
  · rw [← hv i hi,← hu i hi]
    exact hW.vertex _
  · obtain ⟨z,he,hf⟩ := hg a ha
    rw [← he,← hf]
    exact ⟨hW.bounds z,hW.error z⟩
  obtain ⟨z,he,hf⟩ := hg a ha
  obtain ⟨w,he',hf'⟩ := hg b hb
  rw [← he,← hf,← he',← hf']
  exact hord z w

end UniqueCFT.Rigidity.Velocity.Circuit
end
