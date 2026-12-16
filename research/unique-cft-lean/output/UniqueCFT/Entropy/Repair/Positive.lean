module

public import UniqueCFT.Entropy.Repair.Deficit
public import UniqueCFT.Geometry.RepairHalf

/-! All four physical arc deficits are nonnegative pointwise. The
negative arcs use the ordinary full disk after reversing the domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Geometry.RepairField Sweep Set

variable {S : Finset Site → ℝ} {N M R r a : ℝ} {g : CapGraph}

/-- Orientation-corrected pressure drops along the four support circles. -/
structure Positive (F : RepairField) (R r a : ℝ) : Prop where
  first : ∀ θ, 0 ≤ F.deficit r (circleArc (p₀ R r a) (n₀ a) r θ)
  second : ∀ θ, 0 ≤ F.deficit (-R) (circleArc (p₁ R r a) (n₁ a) (-R) θ)
  third : ∀ θ, 0 ≤ F.deficit r (circleArc (p₂ R r a) (n₂ a) r θ)
  fourth : ∀ θ, 0 ≤ F.deficit (-R) (circleArc (p₃ R r a) (n₃ a) (-R) θ)

theorem positive (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hn : 0 < N) (h : Patch g (N*R) (N*r) a) (ho : Ordered a) :
    Positive (field hm g N) R r a := by
  have h₀ : p₀ (N * R) (N * r) a = N • p₀ R r a := by
    rw [p₀, p₀, smul_smul, mul_add, mul_left_comm N 2]
  have h₁ : p₁ (N * R) (N * r) a = N • p₁ R r a := by rw [p₁,p₁,h₀,scale_end]
  have h₂ : p₂ (N * R) (N * r) a = N • p₂ R r a := by rw [p₂,p₂,h₁,← mul_neg,scale_end]
  have h₃ : p₃ (N * R) (N * r) a = N • p₃ R r a := by rw [p₃,p₃,h₂,scale_end]
  constructor
  · exact deficit_nonneg hs hm he hn (by rw [← h₀]; exact h.support₀ ho)
  · exact deficit_nonneg hs hm he hn (by rw [← h₁, mul_neg]; exact h.support₁ ho)
  · exact deficit_nonneg hs hm he hn (by rw [← h₂]; exact h.support₂ ho)
  exact deficit_nonneg hs hm he hn (by rw [← h₃, mul_neg]; exact h.support₃ ho)

end UniqueCFT.Entropy.Repair
end
