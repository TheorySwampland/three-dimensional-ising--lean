module

public import UniqueCFT.Observation.Collision.Label
public import UniqueCFT.Observation.Collision.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From local conditional boxes to the derivative bound

A decomposition uses finitely many ordered labels and dyadic levels.
A nonzero piece specifies a set of removed positions and a conditional
observable on each slice. No integral estimate on a piece is assumed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision.Regime

open MeasureTheory

variable {B Ω X : Type*} [MeasurableSpace B] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace X]
    {m n N : ℕ} (s : Regime)

/-- A local description of a derivative contribution. The amplitude
and volume constants are allowed to trade against one another. -/
def Localized (ρ : Measure B) (p : B → Ω → ℝ) (ξ : Ω → X → ℝ) (μ : Measure X)
    (c K H C : ℝ) (b : Branch N) (F : B × (Fin n → X) → ℝ) : Prop :=
  F = 0 ∨
    ∃ (m : ℕ) (e : Fin b.removed ⊕ Fin m ≃ Fin n) (I : Finset (Fin m))
      (S : Set (Fin b.removed → X)) (V a : ℝ),
      I.card = b.nearby ∧ MeasurableSet S ∧ 0 ≤ V ∧ 0 ≤ a ∧
      (locations μ b.removed).real S ≤ V ^ 2 ∧
      V * a ≤ H * C * (s.volumeFactor b * s.amplitude b) ∧
      (∀ y ∉ S, ∀ z : B × (Fin m → X), F (z.1, assemble e y z.2) = 0) ∧
      (∀ y ∈ S, Slice ρ p ξ μ s.γ c K a (s.boxWidth b I)
        (fun z => F (z.1, assemble e y z.2)))

variable {c K V a H C : ℝ}

private theorem insert_constants (b : Branch N) {I : Finset (Fin m)}
    (hn : b.removed + m = n) (hI : I.card = b.nearby) (hH : 0 ≤ H) (hC : 1 ≤ C)
    (hL : labelConstant K c ≤ C)
    (hVa : V * a ≤ H * C * (s.volumeFactor b * s.amplitude b)) :
    V * (labelConstant K c ^ m * Real.sqrt (m.factorial : ℝ) *
      a * ∏ i, s.boxWidth b I i ^ kappa s.γ) ≤
      H * C ^ n * Real.sqrt (n.factorial : ℝ) * s.cost n b := by
  have hmn : m + 1 ≤ n := by have := b.removed_pos; omega
  have hC₀ := zero_le_one.trans hC
  have hpow : C * labelConstant K c ^ m ≤ C ^ n := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ labelConstant_nonneg hL m) hC₀)
    rw [← pow_succ']
    exact pow_le_pow_right₀ hC hmn
  have hf : Real.sqrt (m.factorial : ℝ) ≤ Real.sqrt (n.factorial : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le (by omega : m ≤ n))
  have hp : 0 ≤ ∏ i, s.boxWidth b I i ^ kappa s.γ := Finset.prod_nonneg
    fun i _ => Real.rpow_nonneg (s.boxWidth_pos b I i).le _
  have hcost := s.cost_nonneg n b
  have hl := labelConstant_nonneg (K := K) (c := c)
  calc
    _ = V * a * (labelConstant K c ^ m * Real.sqrt (m.factorial : ℝ) *
        ∏ i, s.boxWidth b I i ^ kappa s.γ) := by ring
    _ ≤ H * C * (s.volumeFactor b * s.amplitude b) *
        (labelConstant K c ^ m * Real.sqrt (m.factorial : ℝ) *
          ∏ i, s.boxWidth b I i ^ kappa s.γ) :=
      mul_le_mul_of_nonneg_right hVa (by positivity)
    _ = H * (C * labelConstant K c ^ m) * Real.sqrt (m.factorial : ℝ) * s.cost n b := by
      rw [s.cost_eq b hn hI]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hpow hH) hf (Real.sqrt_nonneg _) (by positivity))
      hcost

variable {ρ : Measure B} [IsProbabilityMeasure ρ] {p : B → Ω → ℝ}
    {ξ : Ω → X → ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (mp : ∀ t, Measurable (fun x => p x t)) (hp : ∀ x t, 0 ≤ p x t)
    (hp1 : ∀ x, ∑ t, p x t = 1) (hc : 0 < c) (hK : 1 ≤ K)
    (hH : 0 ≤ H) (hC : 1 ≤ C) (hL : labelConstant K c ≤ C)

include mp hp hp1 hc hK hH hC hL

theorem localized_bound {b : Branch N} {F : B × (Fin n → X) → ℝ}
    (hF : MemLp F 2 (ρ.prod (locations μ n))) (hl : s.Localized ρ p ξ μ c K H C b F) :
    lpNorm F 2 (ρ.prod (locations μ n)) ≤
      H * C ^ n * Real.sqrt (n.factorial : ℝ) * s.cost n b := by
  rcases hl with rfl | ⟨m, e, I, S, V, a, hI, hS, hV, ha, hvol, hVa, hz, hs⟩
  · have hC₀ := zero_le_one.trans hC
    have hcost := s.cost_nonneg n b
    rw [lpNorm_zero]
    positivity
  have hn : b.removed + m = n := by simpa using Fintype.card_congr e
  exact (bound_of_labels e mp hp hp1 ha hc hK (s.boxWidth_pos b I) hV hS hvol hF hz hs).trans
    (s.insert_constants b hn hI hH hC hL hVa)

/-- The cutoff-independent derivative bound from finite conditional
experiments and the geometry of the small clusters. -/
theorem derivative_bound_of_slices {F : B × (Fin n → X) → ℝ}
    {G : Index n N → B × (Fin n → X) → ℝ} (he : F = ∑ i, G i)
    (hi : ∀ i, MemLp (G i) 2 (ρ.prod (locations μ n)))
    (hl : ∀ i, s.Localized ρ p ξ μ c K H C i.2 (G i)) :
    MemLp F 2 (ρ.prod (locations μ n)) ∧
    lpNorm F 2 (ρ.prod (locations μ n)) ≤
      H * s.constant C ^ n * Real.sqrt (n.factorial : ℝ) * s.target n :=
  s.derivative_bound hH (zero_le_one.trans hC) he hi
    (fun i => s.localized_bound mp hp hp1 hc hK hH hC hL (hi i) (hl i))

end UniqueCFT.Observation.Collision.Regime
end
