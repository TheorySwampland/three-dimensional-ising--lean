module

public import UniqueCFT.Model.IsolatedRadius
public import UniqueCFT.Conformal.Pressure.Budget.Dyadic
public import UniqueCFT.Entropy.Isolated.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The isolated cap price in logarithmic coordinates. At almost
every starting radius its geometric series and both weighted dyadic
tails are finite on the chosen lattice trajectory. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Set Real Selection Selection.FiniteArm Entropy.Isolated
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x C r : ℝ}

def capPrice (ν : CriticalState) (t : ℕ → ℝ) (C s : ℝ) :=
  5*C + envelopeCost ν t s + 2 * radiusSeries (envelopeCost ν t) s

theorem capPrice_nonneg (hC : 0 ≤ C) (s : ℝ) : 0 ≤ capPrice ν t C s := by
  have hs : 0 ≤ radiusSeries (envelopeCost ν t) s :=
    tsum_nonneg (fun n => mul_nonneg (by positivity) ENNReal.toReal_nonneg)
  exact add_nonneg (add_nonneg (by positivity) ENNReal.toReal_nonneg)
    (mul_nonneg zero_le_two hs)

theorem seriesCost_eq_capPrice (hr : 0 < r)
    (hs : Summable fun n => radiusTerm (envelopeCost ν t) n (log r)) (L : ℝ) :
    seriesCost r L (radiusFee ν t C) = L/r * capPrice ν t C (log r) := by
  have h₀ := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)
  have h₁ := ((hs.hasSum.add (h₀.mul_right C)).mul_left (2*L/r)).tsum_eq
  rw [seriesCost]
  simp_rw [stepCost_radiusFee ν t C L hr]
  rw [h₁,capPrice,radiusSeries,radiusFee]
  ring

def DyadicSummable (F : ℝ → ℝ) (b : ℝ) : Prop :=
  (Summable fun n : ℕ => F (log (2^n*b)) / 2^n) ∧
  (Summable fun n : ℕ => F (log (b/2^n)) / 2^n)

theorem BalancedTangent.capPrice_dyadic (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (ha : α < 1/2) (C : ℝ) :
    ∀ᵐ b ∂volume.restrict (Ioi (0:ℝ)), DyadicSummable (capPrice ν t C) b := by
  have hlt : α < 1 := by linarith
  have hc := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)).mul_right (5*C)
  filter_upwards [(h.budget hα).dyadic_radii hlt,
    (h.quadruple hα ha).dyadic_radii hlt] with b hb hq
  constructor
  · exact ((hc.add hb.1).add (hq.1.mul_left 2)).congr fun n => by
      simp only [capPrice,div_pow,one_pow]
      ring
  · exact ((hc.add hb.2).add (hq.2.mul_left 2)).congr fun n => by
      simp only [capPrice,div_pow,one_pow]
      ring

end UniqueCFT
end
