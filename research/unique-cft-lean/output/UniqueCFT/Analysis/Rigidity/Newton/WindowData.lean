module

public import UniqueCFT.Analysis.Rigidity.Newton.WindowFace
public import UniqueCFT.Analysis.Rigidity.Newton.Outer

/-! One fixed pair of regular angular endpoints and one physical
angular width work throughout a neighborhood of the parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Data.Scale

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {m : ℕ} {f : (E × ℝ) × ℝ → ℝ}
    {d : Data f a m} (s : d.Scale)

theorem window :
    ∃ M ≥ (1:ℝ), ∃ ρ > (0:ℝ),
      s.reduced ((a,0),-M) ≠ 0 ∧ s.reduced ((a,0),M) ≠ 0 ∧
      ∀ᶠ b in 𝓝 a, Window f s.reduced b s.p s.q (m+1) M ρ := by
  obtain ⟨B,hB,C,hC,δ,hδ,ho⟩ := s.outer
  obtain ⟨ε,hε,he⟩ := s.unscaled
  obtain ⟨M,⟨hl,hr⟩,hm⟩ := (s.endpoints.and (eventually_ge_atTop B)).exists
  refine ⟨M,hB.trans hm,min δ ε,lt_min hδ hε,hl,hr,Window.near ?_⟩
  refine ⟨s.p_pos,s.q_pos,hB.trans hm,lt_min hδ hε,C,hC,min δ ε,lt_min hδ hε,?_⟩
  intro y hy t ht u hu
  have h₁ := min_le_left δ ε
  have h₂ := min_le_right δ ε
  obtain ⟨hf,hg⟩ := ho y (ball_subset_ball h₁ hy) t ⟨ht.1,ht.2.trans h₁⟩ u (hu.trans h₁)
  exact ⟨hf,fun h => hg ((mul_le_mul_of_nonneg_right hm (pow_nonneg ht.1.le _)).trans h),
    he y (ball_subset_ball h₂ hy) t ⟨ht.1,ht.2.trans h₂⟩ u (hu.trans h₂)⟩

end UniqueCFT.Rigidity.Newton.Data.Scale
end
