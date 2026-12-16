module

public import UniqueCFT.Lattice.Fusion.Target

/-! A common choice of error margins for the inner and outer readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

/-- The size bound is fixed before the desired accuracy. -/
structure Tolerance (C K η δ τ : ℝ) : Prop where
  size : 1 ≤ C
  large : 10*C^3 + 1 ≤ K
  linear : 4*C ≤ K
  quadratic : C^2 ≤ K
  positive : 0 < η
  small : η ≤ 1 / 8
  tight : 4*η ≤ δ
  remainder : ((10*C^3)^2 + 1 + C)*η ≤ τ
  unit : τ ≤ 1
  gap : 2*τ ≤ δ

theorem choose_tolerance {C δ ε : ℝ} (hc : 1 ≤ C) (hd : 0 < δ) (he : 0 < ε) :
    ∃ η τ : ℝ, Tolerance C (20*C^3) η δ τ ∧ 2*(20*C^3)*τ ≤ ε := by
  have hc' := zero_lt_one.trans_le hc
  have h₁ : 1 ≤ C^3 := one_le_pow₀ hc
  have h₂ : C ≤ C^3 := by simpa using pow_le_pow_right₀ hc (show 1 ≤ 3 by decide)
  have h₃ : C^2 ≤ C^3 := pow_le_pow_right₀ hc (by decide)
  let K := 20*C^3
  let τ := min 1 (min (δ / 2) (ε / (2*K)))
  have ht : 0 < τ := by unfold τ K; positivity
  let a := (10*C^3)^2 + 1 + C
  have ha : 0 < a := by unfold a; positivity
  let η := min (1/8) (min (δ / 4) (τ / a))
  have hη : 0 < η := by unfold η; positivity
  have hτ := le_min_iff.mp (show τ ≤ _ from min_le_right 1 (min (δ / 2) (ε / (2*K))))
  have h := le_min_iff.mp (show η ≤ _ from min_le_right (1/8) (min (δ / 4) (τ / a)))
  exact ⟨η, τ, ⟨hc, by linarith only [h₁], by linarith only [h₂, h₁],
    by linarith only [h₃, h₁], hη, min_le_left .., by linarith only [h.1],
    (le_div_iff₀' ha).mp h.2, min_le_left .., by linarith only [hτ.1]⟩,
    (le_div_iff₀' (show 0 < 2*K by unfold K; positivity)).mp hτ.2⟩

variable {C K η δ τ : ℝ}

theorem Tolerance.errors (h : Tolerance C K η δ τ) :
    0 < τ ∧ 0 ≤ (10*C^3)^2 * η ∧ η + (10*C^3)^2*η ≤ τ ∧ C + (10*C^3)^2*η ≤ K := by
  have hp := h.positive
  have hc := zero_lt_one.trans_le h.size
  have h₁ : 0 ≤ (10*C^3)^2*η := by positivity
  have h₂ : η + (10*C^3)^2*η ≤ τ := by
    linarith only [h.remainder, mul_nonneg hc.le hp.le]
  exact ⟨by linarith only [hp, h₁, h₂], h₁, h₂, by
    linarith only [h₂, h.unit, h.linear, h.size, hp]⟩

theorem Tolerance.ends (h : Tolerance C K η δ τ) {a₀ a b₀ b u v v' : ℝ}
    (ha : 0 ≤ a₀ ∧ a₀ ≤ a ∧ a ≤ 10*C^3 ∧ a ≤ a₀ + (10*C^3)^2*η)
    (hb : 0 ≤ b₀ ∧ b₀ ≤ b ∧ b₀ ≤ 10*C^3 ∧ b ≤ b₀ + (10*C^3)^2*η)
    (hu : |a₀ - u| ≤ η) (hv : |b₀ - v'| ≤ η) (ho : |v' - v| ≤ C*η) :
    (0 ≤ a ∧ a ≤ K) ∧ (0 ≤ b ∧ b ≤ K) ∧ |u| ≤ K ∧ |v| ≤ K ∧
      |a - u| ≤ τ ∧ |b - v| ≤ τ := by
  obtain ⟨ha₀, ha₁, ha₂, ha₃⟩ := ha
  obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ := hb
  obtain ⟨h₀, h₁, h₂, _⟩ := h.errors
  rw [abs_le] at hu hv ho
  simp only [abs_le]
  have h₃ := h.large
  have h₄ := h.unit
  have h₅ := h.remainder
  have h₆ : 0 < K := by linarith only [h.linear, h.size]
  constructor
  · exact ⟨ha₀.trans ha₁, ha₂.trans (by linarith only [h₃])⟩
  constructor
  · exact ⟨hb₀.trans hb₁, by linarith only [hb₂, hb₃, h₂, h₃, h₄, h.positive]⟩
  constructor
  · constructor <;> linarith only [ha₀, ha₁, ha₂, hu, h₁, h₂, h₃, h₄, h₆, h.linear, h.size]
  constructor
  · constructor <;> linarith only [hb₀, hb₂, hv, ho, h₁, h₃, h₄, h₅, h.linear, h.size]
  constructor
  · constructor <;> linarith only [ha₁, ha₃, hu, h₁, h₂]
  · constructor <;> linarith only [hb₁, hb₃, hv, ho, h₁, h₅]

end UniqueCFT.Fusion

end
