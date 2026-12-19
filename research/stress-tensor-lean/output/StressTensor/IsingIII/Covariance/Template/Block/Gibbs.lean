module

public import StressTensor.IsingIII.Covariance.Template.Block.Moves
public import StressTensor.IsingIII.Fluctuation.Gibbs
import Mathlib.Tactic.Positivity

/-! Telescope the free-boundary Gibbs ratios over single-spin changes.
Both bounds are uniform in the ambient volume. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Block

open QFTModel.Ising3D
open StressTensor.IsingIII.Fluctuation (boxToggle mass_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (freeBoxMass)

variable {R r : ℕ} {p q x : Site} {S U : Finset Site}

private theorem toggle_empty (σ : BoxConfig r) : boxToggle ∅ σ = σ := by
  funext y
  simp [boxToggle]

private theorem toggle_insert (hx : x ∉ S) (σ : BoxConfig r) :
    boxToggle (insert x S) σ = boxToggle {x} (boxToggle S σ) := by
  funext y
  by_cases hy : y.val = x <;> simp [boxToggle, hy, hx]

private theorem commute (S U : Finset Site) (σ : BoxConfig r) :
    boxToggle S (boxToggle U σ) = boxToggle U (boxToggle S σ) := by
  funext y
  by_cases hs : y.val ∈ S <;> by_cases hu : y.val ∈ U <;> simp [boxToggle, hs, hu]

private theorem single (x : Site) : Fluctuation.inside x {x} := by
  intro y hy
  rw [Finset.mem_singleton.mp hy]
  exact Fluctuation.close_self x

private def ratio (β : ℝ) (S : Finset Site) (σ : BoxConfig r) : ℝ :=
  freeBoxMass β (boxToggle S σ) / freeBoxMass β σ

private theorem ratio_insert (β : ℝ) (hx : x ∉ S) (σ : BoxConfig r) :
    ratio β (insert x S) σ = ratio β {x} (boxToggle S σ) * ratio β S σ := by
  simp only [ratio, toggle_insert hx, div_mul_div_cancel₀ (mass_pos β _).ne']

private theorem single_fixed (β : ℝ) (h : ∀ y ∈ U, Fluctuation.apart x y)
    (σ : BoxConfig r) : ratio β {x} (boxToggle U σ) = ratio β {x} σ := by
  induction U using Finset.induction_on with
  | empty => rw [toggle_empty]
  | @insert y U hy ih =>
    rw [toggle_insert hy]
    exact (Fluctuation.ratio_fixed β (h y (Finset.mem_insert_self y U))
      (single x) (single y) (boxToggle U σ)).trans
        (ih fun z hz => h z (Finset.mem_insert_of_mem hz))

/-- Disjoint, well separated blocks have independent likelihood increments. -/
theorem ratio_fixed (β : ℝ) (hpq : apart R p q) (hs : inside R p S) (hu : inside R q U)
    (σ : BoxConfig r) :
    freeBoxMass β (boxToggle S (boxToggle U σ)) / freeBoxMass β (boxToggle U σ) =
      freeBoxMass β (boxToggle S σ) / freeBoxMass β σ := by
  change ratio β S (boxToggle U σ) = ratio β S σ
  induction S using Finset.induction_on with
  | empty => simp only [ratio, toggle_empty, div_self (mass_pos β _).ne']
  | @insert y S hy ih =>
    have ha : ∀ z ∈ U, Fluctuation.apart y z :=
      fun _ hz => hpq.sites hs hu (Finset.mem_insert_self y S) hz
    rw [ratio_insert β hy, ratio_insert β hy, commute S U,
      single_fixed β ha, ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))]

/-- A single temperature- and radius-dependent ratio bound suffices
for all changes within a block. -/
def ratioBound (R : ℕ) (β : ℝ) : ℝ := Fluctuation.ratioBound β ^ (box R).card

theorem one_le_ratioBound (R : ℕ) (β : ℝ) : 1 ≤ ratioBound R β := by
  apply one_le_pow₀
  rw [Fluctuation.ratioBound, Real.one_le_exp_iff]
  positivity

theorem ratio_le (β : ℝ) (hs : inside R p S) (σ : BoxConfig r) :
    freeBoxMass β (boxToggle S σ) / freeBoxMass β σ ≤ ratioBound R β := by
  have hb : 1 ≤ Fluctuation.ratioBound β := by
    rw [Fluctuation.ratioBound, Real.one_le_exp_iff]
    positivity
  refine le_trans (b := Fluctuation.ratioBound β ^ S.card) ?_
    (pow_le_pow_right₀ hb hs.card_le)
  change ratio β S σ ≤ _
  clear hs
  induction S using Finset.induction_on with
  | empty => simp only [ratio, toggle_empty, div_self (mass_pos β _).ne',
      Finset.card_empty, pow_zero, le_refl]
  | @insert y S hy ih =>
    rw [ratio_insert β hy, Finset.card_insert_of_notMem hy, pow_succ']
    exact mul_le_mul (Fluctuation.ratio_le β (single y) _) ih
      (div_nonneg (mass_pos β _).le (mass_pos β _).le) (zero_le_one.trans hb)

end StressTensor.IsingIII.Covariance.Template.Block
end
