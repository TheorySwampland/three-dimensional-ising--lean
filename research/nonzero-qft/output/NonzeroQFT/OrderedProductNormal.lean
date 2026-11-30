module

public import NonzeroQFT.OrderedProductError
public import NonzeroQFT.OrderedProductCoordinates
public import NonzeroQFT.OrderedProductGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The real double-exponential estimates imply normal convergence of the bounded products. -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace NonzeroQFT

/-- The geometric sequence of cutoff radii. -/
def orderedDyadicRadius (R₀ : ℝ) (j : ℕ) : ℝ := R₀ * (2 : ℝ) ^ j

theorem orderedDyadicRadius_succ (R₀ : ℝ) (j : ℕ) :
    orderedDyadicRadius R₀ (j + 1) = 2 * orderedDyadicRadius R₀ j := by
  simp only [orderedDyadicRadius, pow_succ]
  ring

theorem le_orderedDyadicRadius {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (j : ℕ) :
    R₀ ≤ orderedDyadicRadius R₀ j := by
  unfold orderedDyadicRadius
  exact le_mul_of_one_le_right hR₀ (one_le_pow₀ (by norm_num))

theorem orderedDyadicRadius_pow (R₀ : ℝ) (j k : ℕ) :
    (orderedDyadicRadius R₀ j) ^ k = R₀ ^ k * ((2 : ℝ) ^ k) ^ j := by
  simp only [orderedDyadicRadius, mul_pow, ← pow_mul, mul_comm j k]

theorem orderedCutoffTailRate_dyadic (B R₀ : ℝ) (j : ℕ) :
    orderedCutoffTailRate B (orderedDyadicRadius R₀ j) =
      Real.exp (-(Real.log 2 / 2 * Real.exp ((R₀ ^ 2 / (16 * B)) * (4 : ℝ) ^ j))) := by
  rw [orderedCutoffTailRate, orderedDyadicRadius_pow]
  norm_num
  ring_nf

theorem tendsto_orderedDyadicRadius_pow_mul_rate {B R₀ : ℝ}
    (hB : 0 < B) (hR₀ : 0 < R₀) (C : ℝ) (k : ℕ) :
    Tendsto (fun j : ℕ => C * orderedDyadicRadius R₀ j ^ k *
        orderedCutoffTailRate B (orderedDyadicRadius R₀ j)) atTop (𝓝 0) := by
  have hb : 0 < Real.log 2 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have h := summable_dyadic_double_exp (a := R₀ ^ 2 / (16 * B)) (b := Real.log 2 / 2)
    (by positivity) hb (C * R₀ ^ k) ((2 : ℝ) ^ k)
  simpa only [orderedDyadicRadius_pow, orderedCutoffTailRate_dyadic, mul_assoc] using h.tendsto_atTop_zero

/-- The polynomial bound of a bounded product and A39 on one real cube
give local uniform convergence on the entire open convex tube. -/
theorem exists_orderedProduct_cutoffLimit
    {ι κ H : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {U : Set (ι → κ → ℂ)} (hU : IsOpen U) (hconv : Convex ℝ U)
    {c : ι → κ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : Metric.ball (fun i j => (c i j : ℂ)) r ⊆ U)
    (W : ℝ → (ι → κ → ℂ) → H) (k : ℕ)
    {B R₀ K M : ℝ} (hB : 0 < B) (hR₀ : 0 < R₀) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hW : ∀ R, R₀ ≤ R → DifferentiableOn ℂ (W R) U)
    (hglobal : ∀ R, R₀ ≤ R → ∀ z ∈ U, ‖W R z‖ ≤ K * R ^ k)
    (hreal : ∀ R, R₀ ≤ R → ∀ x : ι → κ → ℝ,
      (fun i j => (x i j : ℂ)) ∈ Metric.ball (fun i j => (c i j : ℂ)) r →
      ‖W (2 * R) (fun i j => (x i j : ℂ)) - W R (fun i j => (x i j : ℂ))‖ ≤
        M * (2 * R) ^ k * orderedCutoffTailRate B R) :
    ∃ V : (ι → κ → ℂ) → H, DifferentiableOn ℂ V U ∧
      TendstoLocallyUniformlyOn (fun j => W (orderedDyadicRadius R₀ j)) V atTop U := by
  let R (j : ℕ) := orderedDyadicRadius R₀ j
  let D := (2 : ℝ) ^ k
  let C := (2 * K + M) * (2 * R₀) ^ k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ha : 0 < R₀ ^ 2 / (16 * B) := by positivity
  have hb : 0 < Real.log 2 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hR (j : ℕ) : R₀ ≤ R j := le_orderedDyadicRadius hR₀.le j
  have hRpos (j : ℕ) : 0 < R j := hR₀.trans_le (hR j)
  have hpow (j : ℕ) : (2 * R j) ^ k = (2 * R₀) ^ k * D ^ j := by
    dsimp only [R, orderedDyadicRadius]
    rw [← mul_assoc]
    exact orderedDyadicRadius_pow (2 * R₀) j k
  apply exists_holomorphic_limit_of_dyadic_real_cube_curry hU hconv hr hc
    (F := fun j => W (R j)) (fun j => hW _ (hR j)) hC hD ha hb
  · refine Eventually.of_forall fun j z hz => ?_
    have hj : R (j + 1) = 2 * R j := orderedDyadicRadius_succ R₀ j
    have hle : R j ≤ R (j + 1) := by rw [hj]; linarith [hRpos j]
    calc
      _ ≤ ‖W (R (j + 1)) z‖ + ‖W (R j) z‖ := norm_sub_le _ _
      _ ≤ K * R (j + 1) ^ k + K * R j ^ k :=
        add_le_add (hglobal _ (hR _) _ hz) (hglobal _ (hR _) _ hz)
      _ ≤ K * R (j + 1) ^ k + K * R (j + 1) ^ k :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hRpos j).le hle k) hK)
      _ = 2 * K * ((2 * R₀) ^ k * D ^ j) := by rw [hj, hpow]; ring
      _ ≤ (2 * K + M) * ((2 * R₀) ^ k * D ^ j) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) (by positivity)
      _ = C * D ^ j := by simp only [C, mul_assoc]
  · refine Eventually.of_forall fun j x hx => ?_
    rw [show R (j + 1) = 2 * R j from orderedDyadicRadius_succ R₀ j]
    refine (hreal (R j) (hR j) x hx).trans ?_
    rw [hpow, show orderedCutoffTailRate B (R j) = _ from orderedCutoffTailRate_dyadic B R₀ j]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    calc
      _ ≤ (2 * K + M) * ((2 * R₀) ^ k * D ^ j) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
      _ = C * D ^ j := by simp only [C, mul_assoc]

end NonzeroQFT
