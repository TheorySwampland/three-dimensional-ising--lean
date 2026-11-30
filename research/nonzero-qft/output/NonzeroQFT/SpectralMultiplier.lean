module

public import NonzeroQFT.AngularTube
public import NonzeroQFT.SpectralSupport
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Complex translation multipliers on the coordinate energy–momentum cone (A17). -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Complex Filter Set
open scoped Topology BoundedContinuousFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Coefficients of time and transverse space translation in the spectral representation. -/
def spectralGenerator (u : ℝ × EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℂ :=
  ![-(u.1 : ℂ), I * (u.2 0 : ℝ), I * (u.2 1 : ℝ)]

/-- The exponent in the joint translation multiplier. -/
def spectralTubeExponent (z : Fin 3 → ℂ) (u : ℝ × EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ i, z i * spectralGenerator u i

theorem spectralCone_energy_nonneg {u : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ coordinateSpectralCone) : 0 ≤ u.1 := (abs_nonneg _).trans (hu 0)

theorem norm_spectralGenerator_le {u : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ coordinateSpectralCone) (i : Fin 3) : ‖spectralGenerator u i‖ ≤ u.1 := by
  fin_cases i
  · simp [spectralGenerator, abs_of_nonneg (spectralCone_energy_nonneg hu)]
  · simpa [spectralGenerator] using hu 0
  · simpa [spectralGenerator] using hu 1

@[fun_prop] theorem continuous_spectralGenerator (i : Fin 3) :
    Continuous fun u => spectralGenerator u i := by
  fin_cases i <;> simp [spectralGenerator] <;> fun_prop

@[fun_prop] theorem continuous_spectralTubeExponent (z : Fin 3 → ℂ) :
    Continuous (spectralTubeExponent z) := by
  unfold spectralTubeExponent
  fun_prop

theorem norm_spectralTubeExponent_le (z : Fin 3 → ℂ) {u : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ coordinateSpectralCone) : ‖spectralTubeExponent z u‖ ≤ 3 * ‖z‖ * u.1 := by
  calc
    _ ≤ ∑ i, ‖z i * spectralGenerator u i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖z‖ * u.1 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm z i) (norm_spectralGenerator_le hu i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem coordinateTubeMargin_zero (z : Fin 3 → ℂ) :
    coordinateTubeMargin 0 z = (z 0).re - (|(z 1).im| + |(z 2).im|) := by
  unfold coordinateTubeMargin
  rw [show (Finset.univ.erase 0 : Finset (Fin 3)) = {1,2} by decide]
  simp

@[fun_prop] theorem continuous_spectralTubeMargin : Continuous (coordinateTubeMargin 0) := by
  simp_rw [funext coordinateTubeMargin_zero]
  fun_prop

theorem re_spectralTubeExponent_le (z : Fin 3 → ℂ) {u : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ coordinateSpectralCone) :
    (spectralTubeExponent z u).re ≤ -coordinateTubeMargin 0 z * u.1 := by
  have hp (i : Fin 2) (a : ℝ) : -(a * u.2 i) ≤ |a| * u.1 :=
    (neg_le_abs _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)))
  simp [spectralTubeExponent, Fin.sum_univ_three, spectralGenerator, coordinateTubeMargin_zero,
    Complex.mul_re, Complex.mul_im]
  linarith [hp 0 (z 1).im, hp 1 (z 2).im]

/-- A strict forward time margin absorbs every energy power, uniformly on the cone. -/
theorem spectral_energy_pow_exp_bound {δ E : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E) (n : ℕ) :
    E^n * Real.exp (-δ*E) ≤ n.factorial / δ^n := by
  have hp := Real.pow_div_factorial_le_exp (δ*E) (mul_nonneg hδ.le hE) n
  rw [div_le_iff₀ (by positivity), mul_pow] at hp
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hδ n)]
  simpa [mul_comm] using hp

theorem norm_spectralTubeExp_le (z : Fin 3 → ℂ) {u : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ coordinateSpectralCone) :
    ‖Complex.exp (spectralTubeExponent z u)‖ ≤ Real.exp (-coordinateTubeMargin 0 z * u.1) :=
  (Complex.norm_exp _).le.trans (Real.exp_le_exp.mpr (re_spectralTubeExponent_le z hu))

theorem spectralTubeExp_contracts {z : Fin 3 → ℂ} (hz : 0 ≤ coordinateTubeMargin 0 z)
    (u : coordinateSpectralCone) : ‖Complex.exp (spectralTubeExponent z u)‖ ≤ 1 :=
  (norm_spectralTubeExp_le z u.2).trans <| Real.exp_le_one_iff.mpr <|
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (spectralCone_energy_nonneg u.2)

/-- The bounded continuous multiplier on the joint spectrum, extended by zero
outside the closed forward tube. In its interior it has a derivative in the uniform norm. -/
def spectralTubeMultiplier (z : Fin 3 → ℂ) : coordinateSpectralCone →ᵇ ℂ :=
  if hz : 0 ≤ coordinateTubeMargin 0 z then
    .ofNormedAddCommGroup (fun u => Complex.exp (spectralTubeExponent z u)) (by fun_prop) 1
      (spectralTubeExp_contracts hz)
  else 0

theorem spectralTubeMultiplier_apply {z : Fin 3 → ℂ} (hz : 0 ≤ coordinateTubeMargin 0 z)
    (u : coordinateSpectralCone) :
    spectralTubeMultiplier z u = Complex.exp (spectralTubeExponent z u) := by
  simp [spectralTubeMultiplier, hz]

theorem norm_spectralTubeMultiplier_le_one (z : Fin 3 → ℂ) : ‖spectralTubeMultiplier z‖ ≤ 1 := by
  unfold spectralTubeMultiplier
  split_ifs with hz
  · exact BoundedContinuousFunction.norm_le zero_le_one |>.mpr (spectralTubeExp_contracts hz)
  · simp


/-- Each infinitesimal translation generator, damped by a strictly forward displacement. -/
def spectralTubeDampedGenerator (z : Fin 3 → ℂ) (hz : 0 < coordinateTubeMargin 0 z)
    (i : Fin 3) : coordinateSpectralCone →ᵇ ℂ :=
  .ofNormedAddCommGroup (fun u => spectralGenerator u i * Complex.exp (spectralTubeExponent z u))
    (by fun_prop) (1 / coordinateTubeMargin 0 z) (fun u => by
      rw [norm_mul]
      calc
        _ ≤ u.val.1 * Real.exp (-coordinateTubeMargin 0 z * u.val.1) :=
          mul_le_mul (norm_spectralGenerator_le u.2 i) (norm_spectralTubeExp_le z u.2)
            (norm_nonneg _) (spectralCone_energy_nonneg u.2)
        _ ≤ _ := by simpa using spectral_energy_pow_exp_bound hz (spectralCone_energy_nonneg u.2) 1)

/-- Derivative of the joint multiplier in the Banach space of bounded continuous
functions on the spectral cone. -/
def spectralTubeDerivative (z : Fin 3 → ℂ) (hz : 0 < coordinateTubeMargin 0 z) :
    (Fin 3 → ℂ) →L[ℂ] (coordinateSpectralCone →ᵇ ℂ) :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj (R := ℂ) i).smulRight (spectralTubeDampedGenerator z hz i)

theorem spectralTubeDerivative_apply (z : Fin 3 → ℂ) (hz : 0 < coordinateTubeMargin 0 z)
    (h : Fin 3 → ℂ) (u : coordinateSpectralCone) :
    spectralTubeDerivative z hz h u =
      spectralTubeExponent h u * Complex.exp (spectralTubeExponent z u) := by
  simp [spectralTubeDerivative, spectralTubeDampedGenerator, spectralTubeExponent, Fin.sum_univ_three,
    ContinuousLinearMap.smulRight_apply, add_mul, mul_assoc]

private theorem spectralTubeExponent_add (z h : Fin 3 → ℂ) (u : ℝ × EuclideanSpace ℝ (Fin 2)) :
    spectralTubeExponent (z+h) u = spectralTubeExponent z u + spectralTubeExponent h u := by
  simp [spectralTubeExponent, add_mul, Finset.sum_add_distrib]

private theorem spectral_exp_remainder (a b : ℂ) :
    ‖Complex.exp (a + b) - Complex.exp a - b * Complex.exp a‖ ≤
      ‖b‖^2 * Real.exp (a.re + ‖b‖) := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp b 2
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [Complex.exp_add, show Complex.exp a * Complex.exp b - Complex.exp a - b * Complex.exp a =
    (Complex.exp b - (1+b)) * Complex.exp a by ring, norm_mul, Complex.norm_exp, Real.exp_add]
  calc
    _ ≤ (‖b‖ ^ 2 * Real.exp ‖b‖) * Real.exp a.re := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by ring

private theorem spectralTubeMultiplier_remainder {z h : Fin 3 → ℂ} (hz : 0 < coordinateTubeMargin 0 z)
    (hzh : 0 ≤ coordinateTubeMargin 0 (z+h)) (hh : 3 * ‖h‖ ≤ coordinateTubeMargin 0 z / 2) :
    ‖spectralTubeMultiplier (z+h) - spectralTubeMultiplier z - spectralTubeDerivative z hz h‖ ≤
      (9 * (2 / (coordinateTubeMargin 0 z / 2)^2)) * ‖h‖^2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro u
  simp only [sub_apply, spectralTubeMultiplier_apply hzh,
    spectralTubeMultiplier_apply hz.le, spectralTubeDerivative_apply, spectralTubeExponent_add]
  let δ := coordinateTubeMargin 0 z / 2
  let E := u.val.1
  have hE : 0 ≤ E := spectralCone_energy_nonneg u.2
  have hδ : 0 < δ := half_pos hz
  have harg : (spectralTubeExponent z u).re + ‖spectralTubeExponent h u‖ ≤ -δ * E := by
    have hm := re_spectralTubeExponent_le z u.2
    have hn := (norm_spectralTubeExponent_le h u.2).trans (mul_le_mul_of_nonneg_right hh hE)
    dsimp [δ,E] at *
    linarith
  have hbound : E^2 * Real.exp (-δ * E) ≤ 2/δ^2 := by
    simpa [Nat.factorial] using spectral_energy_pow_exp_bound hδ hE 2
  calc
    _ ≤ ‖spectralTubeExponent h u‖^2 * Real.exp ((spectralTubeExponent z u).re + ‖spectralTubeExponent h u‖) :=
      spectral_exp_remainder _ _
    _ ≤ (3 * ‖h‖ * E)^2 * Real.exp (-δ * E) := by
      gcongr
      · exact norm_spectralTubeExponent_le h u.2
    _ = (9*‖h‖^2) * (E^2 * Real.exp (-δ * E)) := by ring
    _ ≤ _ := by
      calc
        _ ≤ (9 * ‖h‖^2) * (2/δ^2) := mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = _ := by dsimp [δ]; ring

/-- The coordinate spectral inequalities give joint holomorphy in the uniform
multiplier norm throughout the tube (A17). -/
theorem hasFDerivAt_spectralTubeMultiplier {z : Fin 3 → ℂ} (hz : 0 < coordinateTubeMargin 0 z) :
    HasFDerivAt spectralTubeMultiplier (spectralTubeDerivative z hz) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let K := 9 * (2 / (coordinateTubeMargin 0 z / 2)^2)
  have hK : 0 < K := by dsimp [K]; positivity
  have hlim : Tendsto (fun h : Fin 3 → ℂ => coordinateTubeMargin 0 (z+h)) (𝓝 0)
      (𝓝 (coordinateTubeMargin 0 z)) := by
    simpa [Function.comp_def] using (continuous_spectralTubeMargin.comp (continuous_const.add continuous_id)).tendsto (0 : Fin 3 → ℂ)
  have hshift := hlim.eventually (lt_mem_nhds hz)
  have hsmall : 0 < min (coordinateTubeMargin 0 z / 6) (ε/K) :=
    lt_min (by positivity) (div_pos hε hK)
  filter_upwards [hshift, Metric.ball_mem_nhds (0 : Fin 3 → ℂ) hsmall] with h hh hn
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hn
  refine (spectralTubeMultiplier_remainder hz hh.le (by linarith [hn.1])).trans ?_
  change K * ‖h‖^2 ≤ ε * ‖h‖
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using ((lt_div_iff₀ hK).mp hn.2).le)
    (norm_nonneg _)

theorem differentiableOn_spectralTubeMultiplier :
    DifferentiableOn ℂ spectralTubeMultiplier {z | 0 < coordinateTubeMargin 0 z} :=
  fun _ hz => (hasFDerivAt_spectralTubeMultiplier hz).differentiableAt.differentiableWithinAt

end NonzeroQFT
end
