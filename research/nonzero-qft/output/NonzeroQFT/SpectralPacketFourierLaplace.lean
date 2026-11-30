module

public import NonzeroQFT.HankelLaplace
public import NonzeroQFT.HankelSpectrum
public import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Ring

/-! Laplace representation of finite matrix polarizations at fixed transverse momentum. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Set
open scoped ComplexOrder NNReal

/-- A continuous bounded matrix kernel with positive joint time-and-label Hankel
forms has a finite positive energy measure for every fixed complex polarization. -/
theorem exists_spectralPacket_fourier_laplace {G : Type*} {H : ℝ → G → G → ℂ}
    (hGram : ∀ (κ : Type) [Fintype κ] (d : κ → ℂ) (s : κ → ℝ),
      (∀ k, 0 ≤ s k) → ∀ g : κ → G,
        0 ≤ ∑ i, ∑ j, star (d i) * d j * H (s i + s j) (g i) (g j))
    (hc : ∀ i j, ContinuousOn (fun t => H t i j) (Ici 0))
    (hB : ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ i j, ‖H t i j‖ ≤ B)
    {ι : Type} [Fintype ι] (c : ι → ℂ) (g : ι → G) :
    ∃ ρ : FiniteMeasure ℝ≥0, ∀ t : ℝ, 0 ≤ t →
      (∑ i, ∑ j, star (c i) * c j * H t (g i) (g j)) =
        ((∫ E : ℝ≥0, Real.exp (-t * E) ∂ρ.toMeasure : ℝ) : ℂ) := by
  let Q (t : ℝ) := ∑ i, ∑ j, star (c i) * c j * H t (g i) (g j)
  have hcont : ContinuousOn (fun t => (Q t).re) (Ici 0) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul (hc (g i) (g j))
  obtain ⟨B, hB⟩ := hB
  have hbound : ∃ C : ℝ, ∀ t, 0 ≤ t → |(Q t).re| ≤ C := by
    refine ⟨∑ i, ∑ j, ‖star (c i) * c j‖ * B, fun t ht => ?_⟩
    refine (Complex.abs_re_le_norm _).trans ?_
    refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB t ht _ _) (norm_nonneg _)
  obtain ⟨C, hC⟩ := hbound
  have hseq (step : ℝ) (hstep : 0 ≤ step) :
      HankelPositive (fun n : ℕ => (Q ((n : ℝ) * step)).re) := by
    intro κ _ d b n
    let s (i : κ) : ℝ := ((n : ℝ) / 2 + d i) * step
    have hs (i : κ) : 0 ≤ s i := by
      dsimp [s]
      positivity
    have htime (i j : κ) : s i + s j = ((n + d i + d j : ℕ) : ℝ) * step := by
      simp only [s, Nat.cast_add]
      ring
    have h := hGram (κ × ι) (fun i => (b i.1 : ℂ) * c i.2) (fun i => s i.1)
      (fun i => hs i.1) (fun i => g i.2)
    simp only [Fintype.sum_prod_type, htime] at h
    have heq :
        (∑ i : κ, ∑ a : ι, ∑ j : κ, ∑ e : ι,
          star ((b i : ℂ) * c a) * ((b j : ℂ) * c e) *
            H (((n + d i + d j : ℕ) : ℝ) * step) (g a) (g e)) =
        ∑ i : κ, ∑ j : κ, ((b i * b j : ℝ) : ℂ) * Q (((n + d i + d j : ℕ) : ℝ) * step) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Q, Finset.mul_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [heq] at h
    have hre : 0 ≤ Complex.reCLM _ := (Complex.nonneg_iff.mp h).1
    simpa only [map_sum, Complex.reCLM_apply, Complex.re_ofReal_mul] using hre
  have hmesh (k : ℕ) (_ : 0 < k) :
      ∃ μ : FiniteMeasure (Icc (0 : ℝ) 1), ∀ n : ℕ,
        (∫ x, (x : ℝ) ^ n ∂μ.toMeasure) = (Q (n / (k : ℝ))).re := by
    have hstep : 0 ≤ (k : ℝ)⁻¹ := by positivity
    simpa only [div_eq_mul_inv] using (hseq (k : ℝ)⁻¹ hstep).exists_hausdorff_measure
      ⟨C, fun n => hC _ (mul_nonneg (Nat.cast_nonneg n) hstep)⟩
  obtain ⟨ρ, _, hρ, _⟩ := NonzeroQFT.exists_laplaceExtension_of_meshMoments hcont hmesh
  refine ⟨ρ, fun t ht => ?_⟩
  change Q t = _
  have hhalf : t / 2 + t / 2 = t := by ring
  have hnonneg : 0 ≤ Q t := by
    simpa only [hhalf, Q] using hGram ι c (fun _ => t / 2)
      (fun _ => div_nonneg ht (by norm_num)) g
  apply Complex.ext
  · exact (hρ t ht).symm
  · exact (Complex.nonneg_iff.mp hnonneg).2.symm

/-- An exponential decay bound with rate `m` restricts the energy measure of each
fixed complex polarization to energies at least `m`. -/
theorem exists_spectralPacket_fourier_laplace_gap {G : Type*} {H : ℝ → G → G → ℂ} {m : ℝ}
    (hGram : ∀ (κ : Type) [Fintype κ] (d : κ → ℂ) (s : κ → ℝ),
      (∀ k, 0 ≤ s k) → ∀ g : κ → G,
        0 ≤ ∑ i, ∑ j, star (d i) * d j * H (s i + s j) (g i) (g j))
    (hc : ∀ i j, ContinuousOn (fun t => H t i j) (Ici 0))
    (hB : ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ i j, ‖H t i j‖ ≤ B * Real.exp (-m * t))
    {ι : Type} [Fintype ι] (c : ι → ℂ) (g : ι → G) :
    ∃ ρ : FiniteMeasure ℝ, (∀ᵐ E ∂ρ.toMeasure, m ≤ E) ∧
      ∀ t : ℝ, 0 ≤ t → (∑ i, ∑ j, star (c i) * c j * H t (g i) (g j)) =
        ((∫ E : ℝ, Real.exp (-t * E) ∂ρ.toMeasure : ℝ) : ℂ) := by
  let H' (t : ℝ) (i j : G) := (Real.exp (m * t) : ℂ) * H t i j
  have hGram' (κ : Type) [Fintype κ] (d : κ → ℂ) (s : κ → ℝ)
      (hs : ∀ k, 0 ≤ s k) (a : κ → G) :
      0 ≤ ∑ i, ∑ j, star (d i) * d j * H' (s i + s j) (a i) (a j) := by
    refine (hGram κ (fun i => d i * Real.exp (m * s i)) s hs a).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [H', star_mul, Complex.star_def, Complex.conj_ofReal, mul_add, Real.exp_add,
      Complex.ofReal_mul]
    ring
  have hc' (i j : G) : ContinuousOn (fun t => H' t i j) (Ici 0) := by
    apply ContinuousOn.mul _ (hc i j)
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hcancel (t : ℝ) : Real.exp (m * t) * Real.exp (-m * t) = 1 := by
    rw [← Real.exp_add, show m * t + -m * t = 0 by ring, Real.exp_zero]
  obtain ⟨B, hB⟩ := hB
  have hB' (t : ℝ) (ht : 0 ≤ t) (i j : G) : ‖H' t i j‖ ≤ B := by
    dsimp only [H']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (m * t) * (B * Real.exp (-m * t)) :=
        mul_le_mul_of_nonneg_left (hB t ht i j) (Real.exp_pos _).le
      _ = B := by rw [mul_left_comm, hcancel, mul_one]
  obtain ⟨ν, hν⟩ := exists_spectralPacket_fourier_laplace hGram' hc' ⟨B, hB'⟩ c g
  let e (E : ℝ≥0) := m + (E : ℝ)
  have he : Continuous e := continuous_const.add continuous_subtypeVal
  let ρ := ν.map e
  refine ⟨ρ, ?_, fun t ht => ?_⟩
  · rw [FiniteMeasure.toMeasure_map, ae_map_iff (p := fun E : ℝ => m ≤ E)
      he.measurable.aemeasurable (measurableSet_le measurable_const measurable_id)]
    exact ae_of_all _ fun E => le_add_of_nonneg_right E.2
  have hmap :
      (∫ E : ℝ, Real.exp (-t * E) ∂ρ.toMeasure) =
        Real.exp (-m * t) * ∫ E : ℝ≥0, Real.exp (-t * E) ∂ν.toMeasure := by
    have hkernel : Continuous (fun E : ℝ => Real.exp (-t * E)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [FiniteMeasure.toMeasure_map, integral_map he.measurable.aemeasurable
      hkernel.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun E => ?_)
    dsimp [e]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hmap, Complex.ofReal_mul, ← hν t ht]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  symm
  calc
    _ = ((Real.exp (m * t) * Real.exp (-m * t) : ℝ) : ℂ) *
          (star (c i) * c j * H t (g i) (g j)) := by simp only [H', Complex.ofReal_mul]; ring
    _ = _ := by rw [hcancel, Complex.ofReal_one, one_mul]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
