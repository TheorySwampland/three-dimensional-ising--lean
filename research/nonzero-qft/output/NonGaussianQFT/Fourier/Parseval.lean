module

public import NonGaussianQFT.Fourier.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Parseval identities for finite real profiles and summable translation kernels on
the cubic lattice. The covariance comparison only needs the real part of the symbol,
so there is no symmetry assumption on the kernel. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

local notation "𝕋" => UnitAddTorus (Fin 3)

/-- Product probability measure on the dual torus of the integer lattice. -/
abbrev frequencyMeasure : Measure 𝕋 := Measure.pi fun _ => AddCircle.haarAddCircle

/-- Angular coordinates in the interval `(0, 2π]`. Only the phases are continuous. -/
def angle (t : 𝕋) (i : Fin 3) : ℝ :=
  2 * Real.pi * (AddCircle.equivIoc 1 0 (t i)).val

theorem phase_angle (t : 𝕋) (x : Site) : phase (angle t) x = mFourier x t := by
  simp only [phase, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, mFourier,
    ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i _
  have h := fourier_coe_apply (T := 1) (n := x i)
    (x := (AddCircle.equivIoc 1 0 (t i)).val)
  rw [AddCircle.coe_equivIoc] at h
  rw [h]
  congr 1
  simp only [angle, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    Complex.ofReal_one, div_one]
  ring

private theorem continuous_phase (x : Site) : Continuous fun t => phase (angle t) x := by
  simp only [phase_angle]
  exact (mFourier x).continuous

private theorem continuous_wave (u : Profile) : Continuous fun t => wave u (angle t) := by
  unfold wave
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_phase x)

private theorem torus_integrable {E : Type} [NormedAddCommGroup E] {f : 𝕋 → E}
    (hf : Continuous f) : Integrable f frequencyMeasure :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem integral_phase_mul_conj (x y : Site) :
    (∫ t, phase (angle t) x * conj (phase (angle t) y) ∂frequencyMeasure) =
      if y = x then 1 else 0 := by
  simp only [phase_angle]
  simpa only [mFourierLp, ContinuousMap.inner_toLp] using!
    (orthonormal_iff_ite.mp orthonormal_mFourier) y x

private def symbol (G : Site → ℝ) (t : 𝕋) : ℂ := ∑' z, (G z : ℂ) * phase (angle t) z

private theorem continuous_symbol {G : Site → ℝ} (hG : Summable G) : Continuous (symbol G) := by
  exact continuous_tsum (fun z => continuous_const.mul (continuous_phase z))
    hG.norm (fun z _ => by simp only [norm_mul, Complex.norm_real, norm_phase, mul_one, le_rfl])

private theorem symbol_re {G : Site → ℝ} (hG : Summable G) (t : 𝕋) :
    (symbol G t).re = spectrum G (angle t) := by
  have hs : Summable fun z => (G z : ℂ) * phase (angle t) z := by
    apply Summable.of_norm
    simpa only [norm_mul, Complex.norm_real, norm_phase, mul_one] using hG.norm
  simp only [symbol, Complex.re_tsum hs, spectrum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem integral_phase_symbol {G : Site → ℝ} (hG : Summable G) (x y : Site) :
    (∫ t, phase (angle t) x * conj (phase (angle t) y) * symbol G t ∂frequencyMeasure) =
      (G (y - x) : ℂ) := by
  let F := fun (z : Site) (t : 𝕋) =>
    (G z : ℂ) * (phase (angle t) z * conj (phase (angle t) (y - x)))
  have hF (z : Site) : Integrable (F z) frequencyMeasure := by
    apply torus_integrable
    exact continuous_const.mul ((continuous_phase z).mul
      (Complex.continuous_conj.comp (continuous_phase _)))
  have hnorm : Summable fun z => ∫ t, ‖F z t‖ ∂frequencyMeasure := by
    simpa only [F, norm_mul, Complex.norm_real, RCLike.norm_conj, norm_phase, mul_one,
      integral_const, probReal_univ, one_smul] using hG.norm
  have heq (t : 𝕋) :
      phase (angle t) x * conj (phase (angle t) y) * symbol G t = ∑' z, F z t := by
    have hxy : phase (angle t) x * conj (phase (angle t) y) =
        conj (phase (angle t) (y - x)) := by
      rw [← phase_sub, ← phase_neg, neg_sub]
    rw [hxy, symbol, ← tsum_mul_left]
    exact tsum_congr fun z => by dsimp [F]; ring
  simp_rw [heq]
  rw [← integral_tsum_of_summable_integral_norm hF hnorm]
  simp only [F, integral_const_mul, integral_phase_mul_conj, mul_ite, mul_one, mul_zero, tsum_ite_eq']

private theorem integral_wave_symbol {G : Site → ℝ} (hG : Summable G) (u v : Profile) :
    (∫ t, wave u (angle t) * conj (wave v (angle t)) * symbol G t ∂frequencyMeasure) =
      (form G u v : ℂ) := by
  let F := fun (x y : Site) (t : 𝕋) =>
    ((u x : ℂ) * (v y : ℂ)) * (phase (angle t) x * conj (phase (angle t) y) * symbol G t)
  have hF (x y : Site) : Continuous (F x y) :=
    continuous_const.mul (((continuous_phase x).mul
      (Complex.continuous_conj.comp (continuous_phase y))).mul (continuous_symbol hG))
  have heq (t : 𝕋) : wave u (angle t) * conj (wave v (angle t)) * symbol G t =
      ∑ x ∈ u.support, ∑ y ∈ v.support, F x y t := by
    simp only [wave, map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [F]
    ring
  simp_rw [heq]
  rw [integral_finsetSum _ fun x _ =>
    torus_integrable (continuous_finsetSum _ fun y _ => hF x y)]
  simp only [form, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => torus_integrable (hF x y)]
  simp only [F, integral_const_mul, integral_phase_symbol hG]

/-- The spin form for a summable translation kernel has spectral multiplier
`spectrum G`. Taking the real part on the diagonal avoids assuming evenness. -/
theorem form_eq_integral {G : Site → ℝ} (hG : Summable G) (u : Profile) :
    form G u u = ∫ t, spectrum G (angle t) * ‖wave u (angle t)‖ ^ 2 ∂frequencyMeasure := by
  have hi := torus_integrable (((continuous_wave u).mul
    (Complex.continuous_conj.comp (continuous_wave u))).mul (continuous_symbol hG))
  have heq := integral_re hi
  change (∫ t, (wave u (angle t) * conj (wave u (angle t)) * symbol G t).re ∂frequencyMeasure) =
    (∫ t, wave u (angle t) * conj (wave u (angle t)) * symbol G t ∂frequencyMeasure).re at heq
  rw [integral_wave_symbol hG, Complex.ofReal_re] at heq
  rw [← heq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simp only [Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sq_norm, symbol_re hG, mul_comm]

/-- Parseval's identity for the counting measure pairing of finite profiles. -/
theorem dot_eq_integral (u v : Profile) :
    dot u v = ∫ t, (wave u (angle t) * conj (wave v (angle t))).re ∂frequencyMeasure := by
  let δ : Site → ℝ := fun z => if z = 0 then 1 else 0
  have hδ : Summable δ := summable_of_ne_finset_zero (s := {0}) fun z hz => by
    simp only [Finset.mem_singleton] at hz
    simp [δ, hz]
  have hsym (t : 𝕋) : symbol δ t = 1 := by
    rw [symbol, tsum_eq_single (0 : Site)]
    · simp [δ]
    · intro z hz
      simp [δ, hz]
  have hform : form δ u v = dot u v := by
    rw [form, dot_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp [δ]
    · intro y _ hy
      simp [δ, sub_eq_zero, hy]
    · intro hx
      simp [Finsupp.notMem_support_iff.mp hx]
  have heq := integral_wave_symbol hδ u v
  simp only [hsym, mul_one, hform] at heq
  have hi := torus_integrable ((continuous_wave u).mul
    (Complex.continuous_conj.comp (continuous_wave v)))
  have h := integral_re hi
  change (∫ t, (wave u (angle t) * conj (wave v (angle t))).re ∂frequencyMeasure) =
    (∫ t, wave u (angle t) * conj (wave v (angle t)) ∂frequencyMeasure).re at h
  rw [h, heq, Complex.ofReal_re]

theorem dot_self_eq_integral (u : Profile) :
    dot u u = ∫ t, ‖wave u (angle t)‖ ^ 2 ∂frequencyMeasure := by
  simp only [dot_eq_integral, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private theorem continuous_spectrum {G : Site → ℝ} (hG : Summable G) :
    Continuous fun t => spectrum G (angle t) := by
  simp_rw [← symbol_re hG]
  exact Complex.continuous_re.comp (continuous_symbol hG)

/-- A pointwise estimate against a second profile bounds the full quadratic form. -/
theorem form_le_dot_of_spectrum {G : Site → ℝ} (hG : Summable G)
    (u v : Profile) (C : ℝ)
    (h : ∀ θ, spectrum G θ * ‖wave u θ‖^2 ≤ C * ‖wave v θ‖^2) :
    form G u u ≤ C * dot v v := by
  rw [form_eq_integral hG, dot_self_eq_integral, ← integral_const_mul]
  exact integral_mono
    (torus_integrable ((continuous_spectrum hG).mul ((continuous_wave u).norm.pow 2)))
    (torus_integrable (continuous_const.mul ((continuous_wave v).norm.pow 2))) fun t => h (angle t)

private theorem single_dispersion (θ : Fin 3 → ℝ) (i : Fin 3) :
    ‖1 - phase θ (Pi.single i 1)‖ ^ 2 = dispersion (θ i) := by
  rw [phase_single, Int.cast_one, mul_one, norm_one_sub_exp_sq]

private theorem continuous_dispersions :
    Continuous fun t => ∑ i, dispersion (angle t i) := by
  simp_rw [← single_dispersion]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.sub (continuous_phase (Pi.single i 1))).norm.pow 2

theorem norm_wave_difference_sq (v : Profile) (θ : Fin 3 → ℝ) (i : Fin 3) :
    ‖wave (shift (Pi.single i 1) v - v) θ‖ ^ 2 = dispersion (θ i) * ‖wave v θ‖ ^ 2 := by
  rw [wave_sub, wave_shift, ← sub_one_mul, norm_mul, mul_pow, norm_sub_rev, single_dispersion]

/-- The sum of the three one-dimensional dispersions is the symbol of
the nearest-neighbour Dirichlet form. -/
theorem gradientSq_eq_integral (v : Profile) :
    gradientSq v = ∫ t, (∑ i, dispersion (angle t i)) * ‖wave v (angle t)‖ ^ 2
      ∂frequencyMeasure := by
  simp only [gradientSq, dot_self_eq_integral]
  rw [← integral_finsetSum]
  · simp only [norm_wave_difference_sq, Finset.sum_mul]
  · exact fun i _ => torus_integrable ((continuous_wave _).norm.pow 2)

theorem cost_eq_integral (r : ℕ) (v : Profile) :
    cost r v = ∫ t, (1 + (r : ℝ) ^ 2 * ∑ i, dispersion (angle t i)) * ‖wave v (angle t)‖ ^ 2
      ∂frequencyMeasure := by
  have hw := (continuous_wave v).norm.pow 2
  rw [cost, dot_self_eq_integral, gradientSq_eq_integral, ← integral_const_mul, ← integral_add]
  · simp only [add_mul, one_mul, mul_assoc]
  · exact torus_integrable hw
  · exact torus_integrable (continuous_const.mul (continuous_dispersions.mul hw))

private theorem dual_pointwise {a g χ : ℝ} (ha : 0 < a) (hχ : 0 < χ) (h : χ ≤ a * g)
    (w v : ℂ) : 2 * (w * conj v).re - g * ‖w‖ ^ 2 ≤ a * ‖v‖ ^ 2 / χ := by
  have hpair : (w * conj v).re ≤ ‖w‖ * ‖v‖ := by
    simpa only [norm_mul, RCLike.norm_conj] using Complex.re_le_norm (w * conj v)
  rw [le_div_iff₀ hχ]
  apply (mul_le_mul_iff_right₀ ha).mp
  nlinarith only [sq_nonneg (χ * ‖w‖ - a * ‖v‖),
    mul_le_mul_of_nonneg_right h (mul_nonneg hχ.le (sq_nonneg ‖w‖)),
    mul_le_mul_of_nonneg_right hpair (mul_pos ha hχ).le]

/-- A lower bound on the spectral density controls the variational inverse
quadratic form with the massive lattice gradient cost. -/
theorem energy_le_of_spectrum {G : Site → ℝ} (hG : Summable G)
    (r : ℕ) {C χ : ℝ} (hC : 0 < C) (hχ : 0 < χ)
    (h : ∀ θ, χ ≤ C * (1 + (r : ℝ)^2 * ∑ i, dispersion (θ i)) * spectrum G θ)
    (u v : Profile) : 2 * dot u v - form G u u ≤ C * cost r v / χ := by
  have h₁ : Continuous fun t => 2 * (wave u (angle t) * conj (wave v (angle t))).re :=
    continuous_const.mul (Complex.continuous_re.comp
      ((continuous_wave u).mul (Complex.continuous_conj.comp (continuous_wave v))))
  have h₂ : Continuous fun t => spectrum G (angle t) * ‖wave u (angle t)‖ ^ 2 :=
    (continuous_spectrum hG).mul ((continuous_wave u).norm.pow 2)
  have h₃ : Continuous fun t =>
      C * ((1 + (r : ℝ) ^ 2 * ∑ i, dispersion (angle t i)) * ‖wave v (angle t)‖ ^ 2) / χ :=
    (continuous_const.mul ((continuous_const.add
      (continuous_const.mul continuous_dispersions)).mul ((continuous_wave v).norm.pow 2))).div_const χ
  rw [dot_eq_integral, form_eq_integral hG, cost_eq_integral, ← integral_const_mul,
    ← integral_sub (torus_integrable h₁) (torus_integrable h₂), ← integral_const_mul, ← integral_div]
  refine integral_mono (torus_integrable (h₁.sub h₂)) (torus_integrable h₃) fun t => ?_
  dsimp only
  rw [← mul_assoc C]
  have hd : 0 ≤ ∑ i, dispersion (angle t i) := Finset.sum_nonneg fun _ _ => dispersion_nonneg _
  exact dual_pointwise (mul_pos hC (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sq_nonneg _) hd))) hχ (h (angle t)) _ _

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
