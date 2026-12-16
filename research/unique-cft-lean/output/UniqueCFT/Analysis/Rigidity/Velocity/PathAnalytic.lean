module

public import UniqueCFT.Analysis.Rigidity.Velocity.PathSelect
public import UniqueCFT.Analysis.Rigidity.Velocity.RefineBody

/-! Apply the finite sampling principle to an analytic observable.
The radial and gradient conditions hold at every vertex, and the
Lipschitz constant on the edges is independent of the path length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Path

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : E → Set E} {C : ℝ} {S : Set E} {N n : ℕ} {F : E → ℝ} {p : ℕ → E}

theorem samples_of_together (h : Together S C K (N+1)) (hs : S.Nonempty)
    (hp : ∀ i ≤ n, p i ∈ S) :
    Samples p (fun i => K (p i)) n N C := by
  intro s hc hi
  have he : Fintype.card s ≤ N+1 := by simpa only [Fintype.card_coe] using hc
  obtain ⟨V,hV,hL⟩ := h.restrict (p := fun i : s => p i) hs he
    (fun i => hp i (hi _ i.property))
  refine ⟨fun i => if h : i ∈ s then V ⟨i,h⟩ else 0,?_,?_⟩
  · intro i hx
    simp only [dite_eq_left hx]
    exact hV ⟨i,hx⟩
  intro i j hx hy
  simp only [dite_eq_left hx,dite_eq_left hy]
  exact (hL ⟨i,hx⟩ ⟨j,hy⟩).2

variable [FiniteDimensional ℝ E]

theorem analytic (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ (n : ℕ) (p : ℕ → E),
      (∀ i ≤ n, p i ∈ closedBall 0 r) →
      ∃ V : ℕ → E, (∀ i ≤ n, V i ∈ body F C (p i)) ∧
        ∀ i < n, ‖V (i+1)-V i‖ ≤ C*‖p (i+1)-p i‖ := by
  obtain ⟨N,D,_,h⟩ := selection E
  obtain ⟨L,hL,r,hr,hs⟩ := together_body hF hz hn (N+1)
  refine ⟨max L (D*L),hL.trans (le_max_left _ _),r,hr,fun n p hp => ?_⟩
  obtain ⟨V,hV,hc⟩ := h n p (fun i => body F L (p i)) L
    (fun _ _ => body_compact F L _) (fun _ _ => body_convex F L _) (zero_le_one.trans hL)
    (samples_of_together hs (nonempty_closedBall.mpr hr.le) hp)
  refine ⟨V,fun i hi => ?_,fun i hi => (hc i hi).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  exact ⟨(hV i hi).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    (hV i hi).2⟩

end UniqueCFT.Rigidity.Velocity.Path
end
