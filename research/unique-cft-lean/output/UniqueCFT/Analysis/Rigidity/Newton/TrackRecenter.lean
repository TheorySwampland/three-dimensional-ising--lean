module

public import UniqueCFT.Analysis.Rigidity.Newton.TrackBranch

/-! The same finite family and estimates can be used near any
sufficiently close central parameter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {v : (E × ℝ) × ℝ → ℝ} {L U : ℝ}

theorem Targets.recenter (p : Targets v a L U) :
    ∀ᶠ y in 𝓝 a, ∃ q : Targets v y L U, q.B = p.B := by
  obtain ⟨d,hd,hi⟩ := p.inside
  obtain ⟨e,he,hc⟩ := p.uniform
  obtain ⟨D,hD,α,hα,t,ht,hs⟩ := p.short
  have hb : ∀ᶠ y in 𝓝 a, ∀ b ∈ p.B, Branch b y :=
    (eventually_all_finset _).mpr fun b h => (p.branch b h).near
  have hh (r : ℝ) (hr : 0 < r) : ∀ᶠ y in 𝓝 a, ball y (r/2) ⊆ ball a r := by
    filter_upwards [ball_mem_nhds a (half_pos hr)] with y hy z hz
    exact mem_ball.mpr ((dist_triangle _ y _).trans_lt
      ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hy)).trans_eq (add_halves r)))
  filter_upwards [hb,hh d hd,hh e he,hh t ht] with y hy h₁ h₂ h₃
  refine ⟨⟨p.B,p.left,p.right,hy,⟨d/2,half_pos hd,?_⟩,⟨e/2,half_pos he,?_⟩,
    ⟨D,hD,α,hα,t/2,half_pos ht,?_⟩⟩,rfl⟩
  · exact fun z hz r hr => hi z (h₁ hz) r (Ioc_subset_Ioc_right (half_le_self hd.le) hr)
  · intro K hK
    obtain ⟨C,hC,h⟩ := hc K hK
    exact ⟨C,hC,fun z hz r hr u hu w hw =>
      h z (h₂ hz) r (Ioc_subset_Ioc_right (half_le_self he.le) hr) u hu w (h₂ hw)⟩
  exact fun z hz r hr => hs z (h₃ hz) r (Ioc_subset_Ioc_right (half_le_self ht.le) hr)

end UniqueCFT.Rigidity.Newton
end
