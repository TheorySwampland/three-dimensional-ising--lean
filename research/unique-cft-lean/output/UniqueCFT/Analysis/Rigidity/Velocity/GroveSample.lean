module

public import UniqueCFT.Analysis.Rigidity.Velocity.Sample
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-! It suffices to keep one more child than the ambient dimension
when a ball misses the intersection of an arbitrary family of
closed halfspaces. The ball is included in every sampled constraint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {B : ℕ} {u : E} {ρ : ℝ} {g : ι → E} {a : ι → ℝ}

theorem extract (hb : Module.finrank ℝ E + 1 ≤ B) (hr : 0 ≤ ρ)
    (h : ¬∃ w, ‖u-w‖ ≤ ρ ∧ ∀ i,0 ≤ ⟪g i,w⟫ + a i) :
    ∃ b : Fin B → ι, ¬∃ w, ‖u-w‖ ≤ ρ ∧ ∀ i,0 ≤ ⟪g (b i),w⟫ + a (b i) := by
  classical
  rcases isEmpty_or_nonempty ι with he|hi₀
  · exact (h ⟨u,by simpa using hr,fun i => isEmptyElim i⟩).elim
  let K i := closedBall u ρ ∩ {w : E | -a i ≤ ⟪g i,w⟫}
  have hc i : Convex ℝ (K i) :=
    (convex_closedBall _ _).inter (convex_halfSpace_ge (innerSL ℝ (g i)).isLinear _)
  have hk i : IsCompact (K i) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (innerSL ℝ (g i)).continuous)
  by_contra! hn
  have hf (b : Fin B → ι) : ∃ w, ∀ i,w ∈ K (b i) := by
    obtain ⟨w,hw,hs⟩ := hn b
    have hw' : w ∈ closedBall u ρ := by rwa [mem_closedBall,dist_comm,dist_eq_norm]
    exact ⟨w,fun i => ⟨hw',by change -a (b i) ≤ ⟪g (b i),w⟫; linarith only [hs i]⟩⟩
  obtain ⟨w,hw⟩ := helly_sample hb hc hk hf
  refine h ⟨w,?_,fun i => ?_⟩
  · rw [← dist_eq_norm,dist_comm]
    exact mem_closedBall.mp (hw (Classical.choice hi₀)).1
  have hi : -a i ≤ ⟪g i,w⟫ := (hw i).2
  linarith only [hi]

end UniqueCFT.Rigidity.Velocity.Grove
end
