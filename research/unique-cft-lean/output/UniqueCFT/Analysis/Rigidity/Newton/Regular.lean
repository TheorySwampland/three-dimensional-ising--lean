module

public import UniqueCFT.Analysis.Rigidity.Simultaneous

/-! One neighborhood for all moving angular coordinates. Finite
differences in the radial parameter are measured at the smaller
radius. Ordered gaps grow by a bounded factor when moving inward. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric

variable {E : Type*} [NormedAddCommGroup E]

structure Regular (B : Finset (E × ℝ → ℝ)) (a : E) (r K : ℝ) : Prop where
  pos : 0 < r
  one : 1 ≤ K
  bottom : (fun _ => (-1:ℝ)) ∈ B
  top : (fun _ => (1:ℝ)) ∈ B
  bound : ∀ β ∈ B, ∀ y ∈ ball a r, ∀ x ∈ Ioc (0:ℝ) r, β (y,x) ∈ Icc (-1:ℝ) 1
  order : ∀ β ∈ B, ∀ γ ∈ B, ∀ y ∈ ball a r, ∀ z ∈ ball a r, ∀ x ∈ Ioc (0:ℝ) r,
    ∀ s ∈ Ioc (0:ℝ) r, s ≤ x → β (y,x) ≤ γ (y,x) →
      β (z,s) ≤ γ (z,s) ∧ γ (z,s)-β (z,s) ≤ K*(γ (y,x)-β (y,x))
  lip : ∀ β ∈ B, ∀ y ∈ ball a r, ∀ z ∈ ball a r, ∀ x ∈ Ioc (0:ℝ) r, ∀ s ∈ Ioc (0:ℝ) r,
    min x s * |β (y,x)-β (z,s)| ≤ K*(dist y z + |x-s|)

namespace Regular

variable {B : Finset (E × ℝ → ℝ)} {a : E} {r s K : ℝ}

theorem restrict (h : Regular B a r K) (hs : 0 < s) (hu : s ≤ r) : Regular B a s K := by
  have hm : ball a s ⊆ ball a r := ball_subset_ball hu
  have hi : Ioc (0:ℝ) s ⊆ Ioc 0 r := Ioc_subset_Ioc_right hu
  exact ⟨hs,h.one,h.bottom,h.top,
    fun β hb y hy x hx => h.bound β hb y (hm hy) x (hi hx),
    fun β hb γ hg y hy z hz x hx t ht => h.order β hb γ hg y (hm hy) z (hm hz) x (hi hx) t (hi ht),
    fun β hb y hy z hz x hx t ht => h.lip β hb y (hm hy) z (hm hz) x (hi hx) t (hi ht)⟩

end Regular
end UniqueCFT.Rigidity.Newton
end
