module

public import UniqueCFT.Observation.SignalBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Increments of local conditional spin means on two replicas.
The records supplied for each block may be much coarser than the records
used to compute individual site predictors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open scoped Finset

variable {Ω I B A : Type*}

/-- Distribution of independent draws from a finite prior. -/
def pairWeight (p : Ω → ℝ) (z : Ω × Ω) : ℝ := p z.1 * p z.2

theorem pairWeight_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (z : Ω × Ω) :
    0 ≤ pairWeight p z := mul_nonneg (hp _) (hp _)

theorem pairWeight_sum [Fintype Ω] {p : Ω → ℝ} (h1 : ∑ ω, p ω = 1) :
    ∑ z, pairWeight p z = 1 := by
  simp only [pairWeight, Fintype.sum_prod_type, ← Finset.sum_mul_sum, h1, one_mul]

/-- Pair of conditional spin means, evaluated on independent configurations. -/
def pairValue (H : I → Ω → ℝ) (i : I) (z : Ω × Ω) : ℝ := H i z.1 * H i z.2

/-- The increment between two spatial scales, summed over one block of sites. -/
def blockDelta (w : I → ℝ) (H K : I → Ω → ℝ) (s : Finset I) (z : Ω × Ω) : ℝ :=
  ∑ i ∈ s, w i * (pairValue H i z - pairValue K i z)

variable (w : I → ℝ) (H K : I → Ω → ℝ) (s : Finset I)

theorem blockDelta_bound {d r : ℝ} (hw : ∀ i ∈ s, |w i| ≤ d)
    (hH : ∀ i ∈ s, ∀ ω, |H i ω| ≤ r) (hK : ∀ i ∈ s, ∀ ω, |K i ω| ≤ r)
    (z : Ω × Ω) :
    |blockDelta w H K s z| ≤ (#s : ℝ) * (d * (2 * r ^ 2)) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul]
  refine mul_le_mul (hw i hi) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hw i hi))
  refine (abs_sub _ _).trans ?_
  simp only [pairValue, abs_mul, two_mul, sq]
  have hr := (abs_nonneg _).trans (hH i hi z.1)
  exact add_le_add
    (mul_le_mul (hH i hi _) (hH i hi _) (abs_nonneg _) hr)
    (mul_le_mul (hK i hi _) (hK i hi _) (abs_nonneg _) hr)

variable [Fintype Ω] (p : Ω → ℝ) (Z : I → Ω → ℝ)

/-- A block is centered against any test that reads just the two coarse records. -/
theorem blockDelta_centered (R : Ω → A)
    (hH : ∀ i ∈ s, Predicts p (Z i) (H i) R)
    (hK : ∀ i ∈ s, Predicts p (Z i) (K i) R)
    (G : Ω × Ω → ℝ) (hG : ∀ z z' : Ω × Ω, (R z.1, R z.2) = (R z'.1, R z'.2) → G z = G z') :
    ∑ z, pairWeight p z * G z * blockDelta w H K s z = 0 := by
  unfold blockDelta
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h : (∑ z, pairWeight p z * G z * pairValue H i z) =
      ∑ z, pairWeight p z * G z * pairValue K i z :=
    ((Predicts.prod (hH i hi) (hH i hi) G hG).symm.trans
      (Predicts.prod (hK i hi) (hK i hi) G hG))
  calc
    _ = w i * ((∑ z, pairWeight p z * G z * pairValue H i z) -
          ∑ z, pairWeight p z * G z * pairValue K i z) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    _ = 0 := by rw [h, sub_self, mul_zero]

/-- A color consists of blocks whose predictors are determined by the
other blocks' exterior records. This is weaker than joint independence. -/
theorem blockCentered_of_predictors (sites : B → Finset I) (R : B → Ω → A)
    (hH : ∀ b, ∀ i ∈ sites b, Predicts p (Z i) (H i) (R b))
    (hK : ∀ b, ∀ i ∈ sites b, Predicts p (Z i) (K i) (R b))
    (hsep : ∀ b c, c ≠ b → ∀ ω τ, R b ω = R b τ → ∀ i ∈ sites c,
      H i ω = H i τ ∧ K i ω = K i τ) :
    BlockCentered (pairWeight p) (fun b => blockDelta w H K (sites b)) := by
  intro b G hG
  refine blockDelta_centered w H K (sites b) p Z (R b) (hH b) (hK b) G ?_
  intro z z' he
  refine hG z z' fun c hc => Finset.sum_congr rfl fun i hi => ?_
  have h₁ := hsep b c hc _ _ (Prod.mk.inj he).1 i hi
  have h₂ := hsep b c hc _ _ (Prod.mk.inj he).2 i hi
  simp only [pairValue, h₁.1, h₁.2, h₂.1, h₂.2]

/-- The squared cost of one color is the sum of squared block envelopes. -/
theorem blockDelta_subgaussian [Fintype B] (sites : B → Finset I) (R : B → Ω → A)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (hH : ∀ b, ∀ i ∈ sites b, Predicts p (Z i) (H i) (R b))
    (hK : ∀ b, ∀ i ∈ sites b, Predicts p (Z i) (K i) (R b))
    (hsep : ∀ b c, c ≠ b → ∀ ω τ, R b ω = R b τ → ∀ i ∈ sites c,
      H i ω = H i τ ∧ K i ω = K i τ)
    {d r a : ℝ} (hw : ∀ i, |w i| ≤ d) (hbH : ∀ i ω, |H i ω| ≤ r)
    (hbK : ∀ i ω, |K i ω| ≤ r) (ha : 0 ≤ a)
    (hcost : ∑ b, ((#(sites b) : ℝ) * (d * (2 * r ^ 2))) ^ 2 ≤ a ^ 2) :
    Subgaussian (pairWeight p) (fun z => ∑ b, blockDelta w H K (sites b) z) a :=
  (blockCentered_of_predictors w H K p Z sites R hH hK hsep).subgaussian
    (pairWeight_nonneg hp) (pairWeight_sum h1) _
    (fun b => blockDelta_bound w H K (sites b) (fun i _ => hw i)
      (fun i _ => hbH i) (fun i _ => hbK i)) ha hcost

end UniqueCFT.Observation.Signal
end
