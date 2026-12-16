module

public import UniqueCFT.Selection.FiniteArm.Annulus

/-!
# Local geometric budget from finite arm growth

The jth annulus pays the actual arm cost at radius 4^j x exp(s) and
length b 2^j exp(s). Its averaged integral is summable even if the
initial slope at a typical radius has no finite upper bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real

def localTerm (F : ℝ → ℝ → ℝ) (a b : ℝ) (j : ℕ) (s : ℝ) :=
  ∫ x in a..b, F (4^j*x*exp s) (b*2^j*exp s)

def localCost (F : ℝ → ℝ → ℝ) (a b s : ℝ) :=
  1 + ∑' j, localTerm F a b j s

def localBound (α γ B a b : ℝ) :=
  1 + (1 - annulusRatio α γ)⁻¹ * ((b-a) * annulusCost α B a b)

variable {F : ℝ → ℝ → ℝ} {α γ B a b : ℝ}

theorem localBound_nonneg (hγ : 2*α < 1-γ) (hB : 0 ≤ B)
    (ha : 0 < a) (hab : a ≤ b) : 0 ≤ localBound α γ B a b := by
  have := sub_pos.mpr (annulusRatio_lt hγ)
  have := sub_nonneg.mpr hab
  have := ha.trans_le hab
  unfold localBound annulusCost
  positivity

theorem localTerm_eq (F : ℝ → ℝ → ℝ) (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    localTerm F a b j = fun s => ∫ x in a..b, annulus F b j x s := by
  funext s
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  exact (annulus_eq F b j (ha.trans_le hx.1) s).symm

theorem Growth.localTerm_budget (h : Growth α γ B F) (hγ : 2*α < 1-γ)
    (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    Budget α (annulusRatio α γ ^ j * ((b-a)*annulusCost α B a b)) (localTerm F a b j) := by
  rw [localTerm_eq F ha hab, mul_left_comm]
  exact (Budget.interval hab (annulus_measurable h b j)
    (fun _ hx => h.annulus hγ ha hx j)).2

/-- The actual series converges almost everywhere and its smoothed
integral has an explicit finite upper bound. -/
theorem Growth.local_budget (h : Growth α γ B F) (hγ : 2*α < 1-γ)
    (ha : 0 < a) (hab : a ≤ b) :
    (∀ᵐ s, Summable fun j => localTerm F a b j s) ∧
      Budget α (localBound α γ B a b) (localCost F a b) := by
  have hp : 0 ≤ annulusRatio α γ := by unfold annulusRatio; positivity
  have hs := (hasSum_geometric_of_lt_one hp (annulusRatio_lt hγ)).mul_right
    ((b-a)*annulusCost α B a b)
  obtain ⟨hs',hb⟩ := Budget.series (h.localTerm_budget hγ ha hab) hs
  exact ⟨hs',hb.one_add⟩

theorem shiftCost_eq_max (hα : 0 < α) {x : ℝ} (hx : 0 < x) :
    shiftCost α x = max (x ^ α) (x ^ (-α)) := by
  rcases le_total x 1 with h | h
  · rw [shiftCost_small α hx h,max_eq_right]
    exact Real.rpow_le_rpow_of_exponent_ge hx h (by linarith)
  · rw [shiftCost_large α h,max_eq_left]
    exact Real.rpow_le_rpow_of_exponent_le h (by linarith)

/-- The shifted bound for every fixed positive geometric multiplier. -/
theorem Growth.local_shift (h : Growth α γ B F) (hγ : 2*α < 1-γ)
    (ha : 0 < a) (hab : a ≤ b) {x : ℝ} (hx : 0 < x) :
    MeanBound α (fun s => localCost F a b (log x+s))
      (localBound α γ B a b * max (x ^ α) (x ^ (-α))) := by
  rw [mul_comm,← shiftCost_eq_max h.positive hx]
  exact ((h.local_budget hγ ha hab).2.shift x).mean

end UniqueCFT.Selection.FiniteArm
end
