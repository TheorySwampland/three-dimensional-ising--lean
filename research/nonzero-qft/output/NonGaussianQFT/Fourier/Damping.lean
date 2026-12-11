module

public import NonGaussianQFT.Fourier.Basic

/-! Absolute convergence of the damped two-point function and the cosine
expansion of its Fourier transform in a single coordinate. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

open MeasureTheory

theorem abs_spinCorrelation_le_one (ν : CriticalState) (x : Site) : |spinCorrelation ν x| ≤ 1 := by
  unfold spinCorrelation
  refine abs_integral_le_integral_abs.trans ?_
  have hs (σ : SpinConfiguration) (y : Site) : |spinValue σ y| = 1 := by
    unfold spinValue
    split <;> norm_num
  simp [abs_mul, hs]

/-- The product of two-sided geometric weights in any finite dimension is summable. -/
theorem summable_pow_natAbs {ρ : ℝ} (hp : 0 ≤ ρ) (hl : ρ < 1) (d : ℕ) :
    Summable fun x : Fin d → ℤ => ρ ^ (∑ i, (x i).natAbs) := by
  have hℤ : Summable fun j : ℤ => ρ ^ j.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using summable_geometric_of_lt_one hp hl
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    have h := hℤ.mul_of_nonneg ih (fun _ => pow_nonneg hp _) (fun _ => pow_nonneg hp _)
    let e := (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).symm
    convert h.comp_injective e.injective using 1
    funext x
    rw [Fin.sum_univ_succ, pow_add]
    rfl

theorem summable_damped (ν : CriticalState) {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1) :
    Summable (damped ν ρ) := by
  refine Summable.of_norm_bounded (summable_pow_natAbs hp.le hl 3) fun x => ?_
  rw [Real.norm_eq_abs, damped, abs_mul, abs_of_nonneg (pow_nonneg hp.le _)]
  exact mul_le_of_le_one_right (pow_nonneg hp.le _) (abs_spinCorrelation_le_one ν x)

theorem summable_mul_phase_re {G : Site → ℝ} (h : Summable G) (θ : Fin 3 → ℝ) :
    Summable fun z => G z * (phase θ z).re := by
  refine Summable.of_norm_bounded h.norm fun z => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact abs_phase_re_le θ z

/-- Group an absolutely convergent Fourier series by the values of a single coordinate. -/
private theorem hasSum_fibers {f : Site → ℝ} {a : ℝ} (h : HasSum f a) (i : Fin 3) :
    HasSum (fun n : ℤ => ∑' z : Site, if z i = n then f z else 0) a := by
  refine (h.tsum_fiberwise (fun z => z i)).congr_fun fun n => ?_
  rw [tsum_subtype]
  simp [Set.indicator]

theorem summable_slice {G : Site → ℝ} (h : Summable G) (θ : Fin 3 → ℝ) (i : Fin 3) :
    Summable (slice G θ i) :=
  (hasSum_fibers (summable_mul_phase_re h (Function.update θ i 0)).hasSum i).summable

theorem damped_reflect (ν : CriticalState) (ρ : ℝ) (i : Fin 3) (z : Site) :
    damped ν ρ (reflectSite i z) = damped ν ρ z := by
  rw [damped, damped, reflectSite_apply, ν.spinCorrelation_reflect]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [hj]

private theorem transverse_angle_reflect (θ : Fin 3 → ℝ) (i : Fin 3) (z : Site) :
    (∑ j, Function.update θ i 0 j * ((reflectSite i z) j : ℝ)) =
      ∑ j, Function.update θ i 0 j * (z j : ℝ) := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [reflectSite_apply, hj]

theorem slice_neg (ν : CriticalState) (ρ : ℝ) (θ : Fin 3 → ℝ) (i : Fin 3) (n : ℤ) :
    slice (damped ν ρ) θ i (-n) = slice (damped ν ρ) θ i n := by
  unfold slice
  rw [← (reflectSite i).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [damped_reflect, phase, transverse_angle_reflect]
  simp [reflectSite_apply, phase]

private theorem phase_update_re (θ : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) (z : Site) :
    (phase (Function.update θ i s) z).re =
      Real.cos ((∑ j, Function.update θ i 0 j * (z j : ℝ)) + s * z i) := by
  rw [phase, Complex.exp_ofReal_mul_I_re]
  congr 1
  have hs : (∑ j, if j = i then s * (z j : ℝ) else 0) = s * z i := by simp
  rw [← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [hj]

/-- Reflection in the active coordinate cancels the sine term of the Fourier series. -/
private theorem hasSum_transverse_cos (ν : CriticalState) {ρ : ℝ}
    (hp : 0 < ρ) (hl : ρ < 1) (θ : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    HasSum (fun z : Site => damped ν ρ z * (phase (Function.update θ i 0) z).re *
        Real.cos (s * z i)) (spectrum (damped ν ρ) (Function.update θ i s)) := by
  have h := (summable_mul_phase_re (summable_damped ν hp hl) (Function.update θ i s)).hasSum
  have ha := (h.add ((reflectSite i).hasSum_iff.mpr h)).div_const 2
  rw [add_self_div_two] at ha
  refine ha.congr_fun fun z => ?_
  rw [Function.comp_apply, damped_reflect, phase_update_re θ i s, phase_update_re θ i s,
    transverse_angle_reflect, reflectSite_apply, Function.update_self, Int.cast_neg, mul_neg,
    ← sub_eq_add_neg, phase, Complex.exp_ofReal_mul_I_re, Real.cos_add, Real.cos_sub]
  ring

/-- Evaluation along a Fourier coordinate is the cosine transform of the transverse slices. -/
theorem spectrum_update (ν : CriticalState) {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1)
    (θ : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    spectrum (damped ν ρ) (Function.update θ i s) =
      ∑' n : ℤ, slice (damped ν ρ) θ i n * Real.cos (s * n) := by
  symm
  apply HasSum.tsum_eq
  refine (hasSum_fibers (hasSum_transverse_cos ν hp hl θ i s) i).congr_fun fun n => ?_
  rw [slice, ← tsum_mul_right]
  refine tsum_congr fun z => ?_
  by_cases hz : z i = n <;> simp [hz]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
