module

public import UniqueCFT.Conformal.Probe.Endpoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cost of placing two distinct labels in a common small patch.
All other labels remain in the original observation window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Observation.Collision Overlap Set

variable {B Ω X : Type*} {n : ℕ} {i j : Fin n} {γ l r c K : ℝ}

/-- The restricted configuration set for two labels. -/
def pairPatch (i j : Fin n) (S : Set X) : Set (Fin n → X) :=
  {x | x i ∈ S ∧ x j ∈ S}

private def choosePair {Y : Type*} (i j : Fin n) (s u : Y) (k : Fin n) : Y :=
  if k = i ∨ k = j then s else u

private theorem pairPatch_eq (i j : Fin n) (S : Set X) :
    pairPatch i j S = univ.pi (choosePair i j S univ) := by
  ext x
  constructor
  · rintro ⟨hi, hj⟩ k _
    unfold choosePair
    split
    next h => rcases h with rfl | rfl <;> assumption
    · exact mem_univ _
  · intro h
    exact ⟨by simpa [choosePair] using h i (mem_univ _),
      by simpa [choosePair] using h j (mem_univ _)⟩

private theorem widths_pair (hij : i ≠ j) (hl : 0 < l) (hl' : l ≤ 1)
    (hr : 0 < r) (hγ : γ < 3 / 4) :
    (∏ k, choosePair i j r l k ^ kappa γ) ≤ r ^ kappa γ * r ^ kappa γ := by
  let z (p k : Fin n) := if k = p then r ^ kappa γ else 1
  have h (k : Fin n) : choosePair i j r l k ^ kappa γ ≤ z i k * z j k := by
    by_cases h₁ : k = i
    · subst k
      simp [choosePair, z, hij]
    by_cases h₂ : k = j
    · subst k
      simp [choosePair, z, hij.symm]
    simpa [choosePair, z, h₁, h₂] using Real.rpow_le_one hl.le hl' (kappa_pos hγ).le
  have hpos (k : Fin n) : 0 ≤ choosePair i j r l k := by
    unfold choosePair
    split <;> positivity
  refine (Finset.prod_le_prod₀ (fun k _ => Real.rpow_nonneg (hpos k) _)
    (fun k _ => h k)).trans_eq ?_
  rw [Finset.prod_mul_distrib]
  simp [z]

variable [MeasurableSpace B] [MeasurableSpace X] [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {p : B → Ω → ℝ} {ξ : Ω → X → ℝ}
  {ρ : Measure B} [IsProbabilityMeasure ρ] {μ : Measure X} [IsFiniteMeasure μ]

/-- Uniform square bound using the actual conditional spin law. The
number of positions is arbitrary and neither endpoint is frozen. -/
theorem pairPatch_bound (mp : ∀ s, Measurable fun b => p b s)
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1) (mξ : ∀ s, Measurable (ξ s))
    (hc : 0 < c) (hK : 1 ≤ K) (hl : l ≤ 1) (hγ : γ < 3 / 4)
    (hfull : Window ρ p ξ γ c K μ l) {S : Set X}
    (hs : Window ρ p ξ γ c K (μ.restrict S) r) (hij : i ≠ j) :
    (∫ z in univ ×ˢ pairPatch i j S, kernel p ξ n z.1 z.2 ^ 2
      ∂ρ.prod (locations μ n)) ≤
      (labelConstant K c ^ n * Real.sqrt (n.factorial : ℝ)) ^ 2 * r ^ (6 - 4 * γ) := by
  let η := fun k => μ.restrict (choosePair i j S univ k)
  have hw (k : Fin n) : Window ρ p ξ γ c K (η k) (choosePair i j r l k) := by
    unfold η choosePair
    split
    · exact hs
    · simpa only [Measure.restrict_univ] using hfull
  have hi := integrable_weightedMoment_sq (ρ := ρ) (κ := η)
    (A := fun _ _ => 1) (a := 1) mp hp hp1 (fun _ => measurable_const)
    (fun _ _ => le_of_eq abs_one) mξ (fun k => (hw k).integrable)
  have h := (weightedMoment_bound (μ := η) (w := choosePair i j r l)
    (A := fun _ _ => 1) (a := 1) mp hp hp1 (fun _ => measurable_const)
    (fun _ _ => le_of_eq abs_one) zero_le_one hc hK hw).2
  rw [mul_one] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (widths_pair hij hfull.pos hl hs.pos hγ)
    (mul_nonneg (pow_nonneg labelConstant_nonneg n) (Real.sqrt_nonneg _)))
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _),
    mul_pow, ← Real.rpow_add hs.pos, ← Real.rpow_mul_natCast hs.pos.le,
    show (kappa γ + kappa γ) * ((2 : ℕ) : ℝ) = 6 - 4 * γ by unfold kappa; norm_num; ring] at hu
  rw [pairPatch_eq, ← Measure.prod_restrict, Measure.restrict_univ,
    locations, Measure.restrict_pi_pi]
  exact (integral_prod _ hi).trans_le hu

end UniqueCFT.Probe
end
