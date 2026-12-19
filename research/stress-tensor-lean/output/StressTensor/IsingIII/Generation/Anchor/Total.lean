module

public import UniqueCFT.Entropy.Planar.Support

/-! The bounded real multipliers on the full plane record applied to
the vacuum form a total set of test vectors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Anchor

open MeasureTheory Filter
open UniqueCFT.Entropy.Planar
open scoped InnerProductSpace Topology ComplexConjugate

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsFiniteMeasure μ]

theorem total {x : Space m μ}
    (h : ∀ B ∈ readings m m μ, ⟪B (vacuum m μ), x⟫_ℂ = 0) :
    x = 0 := by
  have h₀ := (Fact.out : m ≤ m₀)
  apply Subtype.ext
  change x.val = 0
  refine zero_of_intersections h₀ h₀ (by rw [sup_idem]; exact x.property) ?_
  intro s t hs ht
  let B := RecordBound.indicator_one (μ := μ) (hs.inter ht)
  have hst : MeasurableSet (s ∩ t) := h₀ _ (hs.inter ht)
  have he : (B.op (vacuum m μ)).val = indicatorConstLp 2 hst (measure_ne_top μ _) (1 : ℂ) :=
    Lp.ext ((indicator_vacuum (μ := μ) (hs.inter ht)).trans indicatorConstLp_coeFn.symm)
  rw [← L2.inner_indicatorConstLp_one hst (measure_ne_top μ _), ← he]
  exact h _ ⟨_, B, B.measurable, rfl⟩

theorem matrix_ext {T S : Space m μ →L[ℂ] Space m μ}
    (h : ∀ B ∈ readings m m μ, ∀ D ∈ readings m m μ,
      ⟪B (vacuum m μ), T (D (vacuum m μ))⟫_ℂ =
        ⟪B (vacuum m μ), S (D (vacuum m μ))⟫_ℂ) :
    T = S := by
  apply sub_eq_zero.mp
  refine operator_zero_of_intersections (v := m) (n := m) le_rfl le_rfl (by rw [sup_idem]) ?_
  intro s t hs ht
  let D := RecordBound.indicator_one (μ := μ) (hs.inter ht)
  refine ⟨D.op (vacuum m μ), indicator_vacuum (hs.inter ht), ?_⟩
  apply total
  intro B hB
  rw [sub_apply, inner_sub_right]
  exact sub_eq_zero.mpr (h B hB _ ⟨_, D, D.measurable, rfl⟩)

theorem zero_of_vacuum {T : Space m μ →L[ℂ] Space m μ}
    (hT : T ∈ readings m m μ) (h : T (vacuum m μ) = 0) :
    T = 0 := by
  apply matrix_ext
  intro B _ D hD
  rw [← mul_apply_eq_comp T, (readings_commute _ hT _ hD).eq,
    mul_apply_eq_comp, h, map_zero, zero_apply]

end StressTensor.IsingIII.Generation.Anchor
end
