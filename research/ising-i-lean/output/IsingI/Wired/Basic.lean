module

public import IsingI.Record.Basic
public import NonzeroQFT.PlusBoxLimit
import NonzeroQFT.GriffithsBox

/-! The critical plus-boundary arm and the dyadic sum of layer widths. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The boundary at distance r is fixed to plus. The box expectation sums
over the sites strictly inside it, with each crossing bond included once. -/
def wiredArm : ℕ → ℝ
  | 0 => 1
  | r + 1 => boxExpectation r criticalBeta .plus (fun σ => localSpin .plus σ 0)

@[simp] theorem wiredArm_zero : wiredArm 0 = 1 := rfl

theorem wiredArm_succ (r : ℕ) :
    wiredArm (r+1) = boxExpectation r criticalBeta .plus (fun σ => localSpin .plus σ 0) := rfl

theorem wiredArm_nonneg (r : ℕ) : 0 ≤ wiredArm r := by
  cases r with
  | zero => exact zero_le_one
  | succ r => exact boxExpectation_plus_origin_nonneg criticalBeta_nonneg r

theorem wiredArm_le_one (r : ℕ) : wiredArm r ≤ 1 := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact (le_abs_self _).trans (boxExpectation_localSpin_abs_le_one r criticalBeta .plus 0)

theorem wiredArm_antitone : Antitone wiredArm := by
  apply antitone_nat_of_succ_le
  rintro (_ | r)
  · exact wiredArm_le_one 1
  · exact boxExpectation_plus_origin_antitone criticalBeta_nonneg (Nat.le_succ r)

/-- The predicted width of a layer at magnetization level √q(r). -/
def wiredCost (ν : CriticalState) (r : ℕ) : ℝ :=
  (r : ℝ) * (Record.bubble ν r / Record.mass ν r)

/-- Sum over every power of two from one through 2^m, including both endpoints. -/
def wiredTime (ν : CriticalState) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), wiredCost ν (2^j)

/-- A depth reaching each magnetization level, with an upper bound on the
width of each successive layer. The additive step allows integer rounding. -/
def WiredLayerBound (ν : CriticalState) : Prop :=
  ∃ (d : ℕ → ℕ) (K : ℝ), 0 < K ∧
    (∀ m : ℕ, wiredArm (d m) ≤ 12 * Real.sqrt (axialCorrelation ν (2^m))) ∧
    ∀ m : ℕ, (d (m+1) : ℝ) ≤ d m + 1 + K * wiredCost ν (2^(m+1))

/-- At a fixed multiple of the accumulated width the arm has dropped to the
level for radius 2^m. -/
def WiredTimeBound (ν : CriticalState) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
    wiredArm ⌈C * wiredTime ν m⌉₊ ≤ 12 * Real.sqrt (axialCorrelation ν (2^m))

/-- One constant controls the arm at all records of the specified exponent. -/
def WiredRecordBound (ν : CriticalState) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, IsBubbleRecord ν δ r →
    wiredArm r ≤ K * Real.sqrt (axialCorrelation ν r)

end IsingI
end
