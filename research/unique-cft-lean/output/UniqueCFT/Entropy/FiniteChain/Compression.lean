module

public import UniqueCFT.Entropy.FiniteChain.Erase

/-!
# Compression of the variational test to the commuting partner

Averaging the test operator preserves the linear term and decreases
each quadratic penalty. The reverse direction inserts operators already
in the fixed algebra. No condition on the partner's type is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Chart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {n : ℕ} (e : Chart F n)

theorem erase_square (ρ : Form H) (hn : n ≠ 0) (hρ : ∀ X, 0 ≤ (ρ (star X*X)).re)
    (X : H →L[ℂ] H) :
    (ρ (star (e.erase X) * e.erase X)).re ≤ (e.average ρ (star X * X)).re := by
  have h := e.average_nonneg ρ hρ (X - e.erase X)
  change 0 ≤ (ρ (e.erase (star (X - e.erase X) * (X - e.erase X)))).re at h
  have hc := e.erase_commutes X
  rw [star_sub, sub_mul, erase_sub, e.mul_erase (star_mem hc),
    e.erase_sub X (e.erase X), e.erase_fixed hn hc, sub_self, mul_zero, sub_zero,
    mul_sub, erase_sub, erase_mul _ _ hc, erase_star, map_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

private theorem cofinal_sup {α β : Type*} [Nonempty α] [Nonempty β]
    (f : α → ℝ) (g : β → ℝ) (h₁ : ∀ x, ∃ y, f x ≤ g y) (h₂ : ∀ y, ∃ x, g y ≤ f x) :
    (⨆ x, f x) = ⨆ y, g y := by
  have he : BddAbove (Set.range f) ↔ BddAbove (Set.range g) := by
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b, Set.forall_mem_range.mpr fun y =>
        let ⟨x,hx⟩ := h₂ y
        hx.trans (hb (Set.mem_range_self x))⟩
    · rintro ⟨b,hb⟩
      exact ⟨b, Set.forall_mem_range.mpr fun x =>
        let ⟨y,hy⟩ := h₁ x
        hy.trans (hb (Set.mem_range_self y))⟩
  by_cases hb : BddAbove (Set.range f)
  · apply le_antisymm
    · refine ciSup_le fun x => ?_
      obtain ⟨y,hy⟩ := h₁ x
      exact hy.trans (le_ciSup (he.mp hb) y)
    · refine ciSup_le fun y => ?_
      obtain ⟨x,hx⟩ := h₂ y
      exact hx.trans (le_ciSup hb x)
  rw [ciSup_of_not_bddAbove hb, ciSup_of_not_bddAbove (mt he.mpr hb)]

theorem score_average (ρ σ : Form H) (hn : n ≠ 0) (hfp : Apart F P)
    (hρ : ∀ X, 0 ≤ (ρ (star X*X)).re) (hσ : ∀ X, 0 ≤ (σ (star X*X)).re)
    {t : ℝ} (ht : 0 < t) :
    FiniteChain.score (join F P) (e.average ρ) (e.average σ) t = FiniteChain.score P ρ σ t := by
  unfold FiniteChain.score
  apply cofinal_sup
  · intro X
    refine ⟨⟨_, e.erase_mem hn hfp X.property⟩, sub_le_sub le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left (e.erase_square ρ hn hρ X.val) ht.le) ?_)⟩
    simpa only [star_star, e.erase_star] using e.erase_square σ hn hσ (star X.val)
  · intro X
    refine ⟨⟨X.val, le_join_right F P X.property⟩, le_of_eq ?_⟩
    have h₁ := hfp.symm X.property
    have he (τ : Form H) {Y : H →L[ℂ] H} (hy : Y ∈ F.commutant) :
        e.average τ Y = τ Y := congrArg τ (e.erase_fixed hn hy)
    rw [he ρ h₁, he ρ (mul_mem (star_mem h₁) h₁), he σ (mul_mem h₁ (star_mem h₁))]

end UniqueCFT.Entropy.PulseWord.Algebra.Chart
end
