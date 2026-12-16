module

public import UniqueCFT.Lattice.Observation.SignalLattice
public import UniqueCFT.Lattice.Observation.SignalTiling
import UniqueCFT.Lattice.Wiring.Axial
import NonGaussianQFT.Mirror.MMS
import Mathlib.Tactic.Positivity

/-! The actual predictor hierarchy for any subfamily of an arbitrary
finite free domain. Width one starts at the raw spins. All subsequent
layers use the exact Gibbs boundary projections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI Signal
open scoped Finset

variable {D : Finset Site} {I : Type*} (a : I → ↥D)

/-- The terminal radius of step k is the block width `2 ^ k`. -/
def predictorRadius : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ k

theorem predictorRadius_le (k : ℕ) : predictorRadius k ≤ 2 ^ k := by
  cases k with
  | zero => simp [predictorRadius]
  | succ k => rw [predictorRadius, pow_succ]; omega

def gridPredictor (k : ℕ) : I → (↥D → Bool) → ℝ := shellPredictor a (predictorRadius k)

theorem gridPredictor_zero : gridPredictor a 0 = spin a := shellPredictor_zero a

/-- Common size bound for both endpoints of step k. -/
def gridEnvelope (ν : CriticalState) (C : ℝ) (k : ℕ) : ℝ :=
  C * Real.sqrt (axialCorrelation ν (2 ^ (k - 1)))

theorem exists_gridEnvelope (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : Finset Site} {J : Type*} (x : J → ↥T) (k : ℕ) (i : J)
      (ω : ↥T → Bool), |gridPredictor x k i ω| ≤ gridEnvelope ν C k ∧
      |gridPredictor x (k + 1) i ω| ≤ gridEnvelope ν C k := by
  obtain ⟨A, hA, h⟩ := Wiring.exists_arm_axial ν
  let C := max A (Real.sqrt (axialCorrelation ν 1))⁻¹
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro T J x k i ω
  have he (s : ℕ) (hs : 0 < s) :
      |shellPredictor x s i ω| ≤ C * Real.sqrt (axialCorrelation ν s) :=
    (abs_shellPredictor_le_arm x hs i ω).trans ((h s).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
  constructor
  · cases k with
    | zero =>
      rw [gridPredictor_zero, gridEnvelope, Nat.zero_sub, pow_zero]
      have h₁ : |spin x i ω| = 1 := by
        unfold spin
        cases ω (x i) <;> simp [DSS.sgn]
      have hp := Wiring.sqrt_axial_pos ν 1
      rw [h₁]
      exact (inv_mul_cancel₀ hp.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
    | succ k => exact he (2 ^ k) (by positivity)
  · refine (he (2 ^ k) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (ν.axial_antitone (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))) hC.le

variable [Fintype I]

/-- Construction of all the centering and locality data at one scale
from an injective selection of reported spins. -/
def gridPredictorStep (ha : Function.Injective a) (k : ℕ) {V x r : ℝ}
    (hsize : ((2 ^ k : ℕ) : ℝ) ^ 3 ≤ V * x ^ 3)
    (hb : ∀ i ω, |gridPredictor a k i ω| ≤ r ∧ |gridPredictor a (k + 1) i ω| ≤ r) :
    PredictorStep (gridPrior D) (spin a) (gridPredictor a k) (gridPredictor a (k + 1))
      GridColor.Color ↥(GridColor.blocks (fun i => (a i).val) (2 ^ k)) (↥D → Bool) V 1 x r where
  coloring := GridColor.coloring (fun i => (a i).val) (2 ^ k)
  record c b := blockRecord a
    ((GridColor.coloring (fun i => (a i).val) (2 ^ k)).sites c b) (2 ^ k)
  before _ _ _ hi := shellPredictor_predicts a _ hi (predictorRadius_le k)
  after _ _ _ hi := shellPredictor_predicts a _ hi le_rfl
  separated c b b' hne ω τ hω i hi := by
    let U := (GridColor.coloring (fun i => (a i).val) (2 ^ k)).sites c b
    have hsep (j : I) (hj : j ∈ U) : 2 ^ k + 2 ^ k ≤ latticeRadius ((a j).val - (a i).val) := by
      rw [← two_mul]
      exact GridColor.separated (fun i => (a i).val) _ (by positivity) hne hi hj
    exact ⟨shellPredictor_eq_of_separated a U
      (fun j hj => (Nat.add_le_add_right (predictorRadius_le k) _).trans (hsep j hj)) hω,
      shellPredictor_eq_of_separated a U hsep hω⟩
  size c b := by
    rw [one_pow, mul_one]
    exact (Nat.cast_le.mpr (GridColor.card_sites (fun i => (a i).val) (2 ^ k) (by positivity)
      (Subtype.val_injective.comp ha) c b)).trans (by push_cast at *; exact hsize)
  bound_before i ω := (hb i ω).1
  bound_after i ω := (hb i ω).2

end UniqueCFT.Observation.Gibbs
end
