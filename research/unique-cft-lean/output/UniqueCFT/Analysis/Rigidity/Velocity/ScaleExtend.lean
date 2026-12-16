module

public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleTest
public import UniqueCFT.Analysis.Rigidity.Velocity.IncrementObstruction
import Mathlib.Tactic.Linarith

/-! Extension of a velocity assignment by one half-space constraint
when the former points admit a common scale profile at the new point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Blend

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι]
    {u : ℝ → ℝ} {C L ε A D m a δ : ℝ} {x v : ι → E} {y : E} {g : E →L[ℝ] ℝ}

theorem extend (h : Blend u C L) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hD : 0 ≤ D) (hr : ∀ r, |u r-A| ≤ D) (hB : D+(2*L+ε) ≤ A-m)
    (hi : ∀ i j, ‖v j-v i-A • (x j-x i)‖ ≤ D*‖x j-x i‖)
    (ha : ∀ i, a ≤ g (v i+ray u (y-x i)) + ‖g‖*(ε*‖y-x i‖)) :
    ∃ w, a ≤ g w ∧ ∀ i, Increment A m (x i) y (v i) w := by
  by_contra hn
  obtain ⟨p,hp,ht,ho⟩ := increment_obstruction hD
    (show D ≤ A-m by linarith only [hB,hL,hε]) hi hn
  exact ho.not_ge (h.test hL hε hp ht hD hr hB ha)

theorem midpoint (h : Blend u C L) (hδ : 0 ≤ δ) (t : ℝ) :
    |u t-(C+1)/2| ≤ (C-1)/2+δ := by
  obtain ⟨ha,hb⟩ := h.bounds t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem extend_rate (h : Blend u C ε) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hi : ∀ i j, Increment ((C+1)/2) (1-δ) (x i) (x j) (v i) (v j))
    (ha : ∀ i, a ≤ g (v i+ray u (y-x i)) + ‖g‖*(2*ε*‖y-x i‖)) :
    ∃ w, a ≤ g w ∧ ∀ i, Increment ((C+1)/2) (1-δ-4*ε) (x i) y (v i) w := by
  have hC := (h.bounds 0).1.trans (h.bounds 0).2
  apply h.extend hε (show 0 ≤ 2*ε by linarith)
    (show 0 ≤ (C-1)/2+δ by linarith) (h.midpoint hδ) (by linarith) _ ha
  intro i j
  rw [show (C-1)/2+δ = (C+1)/2-(1-δ) by linarith]
  exact hi i j

end UniqueCFT.Rigidity.Velocity.Blend
end
