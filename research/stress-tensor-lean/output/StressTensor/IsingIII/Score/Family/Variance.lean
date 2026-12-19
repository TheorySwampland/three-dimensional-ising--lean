module

public import StressTensor.IsingIII.Score.Family.Control
public import StressTensor.IsingIII.Score.Quadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Row sums control the means of the pair products. The normalized
covariance sum gives the second moment of their centered average. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open MeasureTheory ProbabilityTheory

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {m : ℕ} {X Y : Fin m → Ω → ℝ} {B : ℝ}

omit [IsProbabilityMeasure ρ] in
theorem RowBound.diagonal (h : RowBound ρ X B) (i : Fin m) :
    (∫ ω, (X i ω) ^ 2 ∂ρ) ≤ B := by
  simp only [sq]
  refine (le_abs_self _).trans (?_ : |∫ ω, X i ω * X i ω ∂ρ| ≤ B)
  exact (Finset.single_le_sum (f := fun j => |∫ ω, X i ω * X j ω ∂ρ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (h i)

omit [IsProbabilityMeasure ρ] in
theorem RowBound.mean (hx : RowBound ρ X B) (hy : RowBound ρ Y B)
    (hX : ∀ i, Integrable (fun ω => X i ω ^ 2) ρ)
    (hY : ∀ i, Integrable (fun ω => Y i ω ^ 2) ρ)
    (hp : ∀ i, Integrable (fun ω => X i ω * Y i ω) ρ) (i : Fin m) :
    |∫ ω, X i ω * Y i ω ∂ρ| ≤ B := by
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ ω, (X i ω ^ 2 + Y i ω ^ 2) / 2 ∂ρ := by
      apply integral_mono (hp i).abs (((hX i).add (hY i)).div_const _)
      intro ω
      change |X i ω * Y i ω| ≤ (X i ω ^ 2 + Y i ω ^ 2) / 2
      rw [abs_le]
      constructor <;> nlinarith only [sq_nonneg (X i ω + Y i ω), sq_nonneg (X i ω - Y i ω)]
    _ ≤ B := by
      rw [integral_div, integral_add (hX i) (hY i)]
      linarith only [hx.diagonal i, hy.diagonal i]

/-- Sum of covariances of the individual products. -/
def covarianceSum (ρ : Measure Ω) (X Y : Fin m → Ω → ℝ) : ℝ :=
  ∑ i, ∑ j, ((∫ ω, (X i ω * Y i ω) * (X j ω * Y j ω) ∂ρ) -
    (∫ ω, X i ω * Y i ω ∂ρ) * (∫ ω, X j ω * Y j ω ∂ρ))

theorem average_square (hp : ∀ i, MemLp (fun ω => X i ω * Y i ω) 2 ρ) :
    Integrable (fun ω => average ρ X Y ω ^ 2) ρ ∧
      (∫ ω, average ρ X Y ω ^ 2 ∂ρ) = ((m : ℝ)⁻¹) ^ 2 * covarianceSum ρ X Y := by
  let Z (i : Fin m) (ω : Ω) := X i ω * Y i ω
  let S := ∑ i, Z i
  have hZ : ∀ i, MemLp (Z i) 2 ρ := hp
  have hS : MemLp S 2 ρ := memLp_finsetSum' _ fun i _ => hZ i
  have he : average ρ X Y = fun ω =>
      (m : ℝ)⁻¹ * (S ω - ∫ w, S w ∂ρ) := by
    funext ω
    simp only [S, Finset.sum_apply, integral_finsetSum _ (fun i _ =>
      (hZ i).integrable (by norm_num)), Z, average, Finset.sum_sub_distrib]
  rw [he]
  constructor
  · exact ((hS.sub (memLp_const _)).const_mul _).integrable_sq
  have hv : variance S ρ = covarianceSum ρ X Y := by
    rw [show S = ∑ i, Z i from rfl, variance_sum hZ]
    simp only [covariance_eq_sub (hZ _) (hZ _), Pi.mul_apply, Z, covarianceSum]
  simp only [mul_pow, integral_const_mul, ← variance_eq_integral hS.aemeasurable, hv]

theorem controlled_of_covariance (hm : 0 < m)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hx : RowBound ρ X B) (hy : RowBound ρ Y B)
    (hl : LinearBound ρ X B) (hr : LinearBound ρ Y B)
    (hXX : ∀ i, Integrable (fun ω => X i ω ^ 2) ρ)
    (hYY : ∀ i, Integrable (fun ω => Y i ω ^ 2) ρ)
    (hp : ∀ i, MemLp (fun ω => X i ω * Y i ω) 2 ρ)
    (hcov : covarianceSum ρ X Y ≤ (m : ℝ) * B) : Controlled ρ X Y B := by
  obtain ⟨hi, he⟩ := average_square hp
  refine ⟨hX, hY, hl, hr, hx.mean hy hXX hYY
    (fun i => (hp i).integrable (by norm_num)), hi, ?_⟩
  rw [he]
  refine (mul_le_mul_of_nonneg_left hcov (sq_nonneg _)).trans_eq ?_
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  field_simp

end StressTensor.IsingIII.Score
end
