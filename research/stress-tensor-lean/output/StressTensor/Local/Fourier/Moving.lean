module

public import StressTensor.Local.Fourier.Weak
import UniqueCFT.Observation.CellCovariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform control of the moving direction and the moving phase.
The first uses positivity of the ordered lattice two-point function.
The second uses the Lipschitz bound for sine. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open Filter MeasureTheory Metric QFTInfra.Foundation QFTModel.Ising3D UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}

/-- A vanishing Schwartz perturbation with fixed bounded support is
small in the second moment of the changing lattice law. -/
theorem square_zero (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) {F : ℝ → RealTest}
    (ht : Tendsto F (𝓝[>] 0) (𝓝 0)) {r : ℝ} (hr : 0 < r)
    (hs : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x ∉ closedBall (0 : Point 2) r, F a x = 0) :
    Tendsto (fun a => square (rescaledFieldLaw ν a (z a)) (F a)) (𝓝[>] 0) (𝓝 0) := by
  let b : ContDiffBump (0 : Point 2) := ⟨r, r+1, hr, lt_add_one _⟩
  let χ : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  let q : Seminorm ℝ RealTest := SchwartzMap.seminorm ℝ 0 0
  have hq : Continuous q :=
    (schwartz_withSeminorms ℝ (Point 2) ℝ).continuous_seminorm (0,0)
  have hb := (((hq.tendsto _).comp ht).pow 2).mul (square_limit hl χ)
  simp only [map_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at hb
  refine squeeze_zero' (.of_forall fun _ => square_nonneg _ _) ?_ hb
  filter_upwards [self_mem_nhdsWithin, hs] with a ha h
  have he (x : Point 2) : |F a x| ≤ (q (F a) • χ) x := by
    change |F a x| ≤ q (F a) * b x
    by_cases hx : x ∈ closedBall (0:Point 2) r
    · rw [b.one_of_mem_closedBall hx, mul_one, ← Real.norm_eq_abs]
      exact SchwartzMap.norm_le_seminorm ℝ (F a) x
    rw [h x hx, abs_zero]
    exact mul_nonneg (apply_nonneg _ _) b.nonneg
  have hcmp := Ward.compare_moment ν ha (z a) (f := fun _ : Fin 2 => F a)
    (g := fun _ => q (F a) • χ) (fun _ => he)
  rw [← square_eq, ← square_eq, abs_of_nonneg (square_nonneg _ _)] at hcmp
  refine hcmp.trans_eq ?_
  simp only [square, map_smul, smul_eq_mul, mul_pow, integral_const_mul, Function.comp_apply]

theorem direction_error (hi : IntegrableFieldProducts μ) (f g g' : RealTest) :
    |pairing μ f g - pairing μ f g'| ≤ Real.sqrt (square μ (g-g')) := by
  have hm : MemLp (fun ω : TemperedField => ω (g-g')) 2 μ.toMeasure :=
    (memLp_two_iff_integrable_sq (continuous_eval_const _).aestronglyMeasurable).mpr
      (hi.sq_eval _)
  have hb := Observation.integral_abs_le_of_sq hm (Real.sqrt_nonneg (square μ (g-g')))
    (Real.sq_sqrt (square_nonneg μ (g-g'))).symm.le
  rw [pairing, pairing, ← integral_sub (pairing_integrable hi f g) (pairing_integrable hi f g')]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ hb)
  apply integral_mono ((pairing_integrable hi f g).sub (pairing_integrable hi f g')).abs
    (hi.eval (g-g')).abs
  intro ω
  simp only [Pi.sub_apply, map_sub, ← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

theorem phase_error (hi : IntegrableFieldProducts μ) (c : ℝ) (f g : RealTest) :
    |pairing μ (c • f) g - pairing μ f g| ≤ |c-1| * (square μ f + square μ g) := by
  have h1 := pairing_integrable hi (c • f) g
  have h2 := pairing_integrable hi f g
  rw [pairing, pairing, ← integral_sub h1 h2, square, square,
    ← integral_add (hi.sq_eval f) (hi.sq_eval g), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (h1.sub h2).abs
    (((hi.sq_eval f).add (hi.sq_eval g)).const_mul _) fun ω => ?_)
  simp only [map_smul, smul_eq_mul, ← sub_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)).trans ?_
  rw [← sub_one_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith only [sq_abs (ω f), sq_abs (ω g), sq_nonneg (|ω f|-|ω g|),
      sq_nonneg (ω f), sq_nonneg (ω g)]) (abs_nonneg _)

end StressTensor.Local.Fourier
end
