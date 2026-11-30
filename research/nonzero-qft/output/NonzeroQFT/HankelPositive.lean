module

public import NonzeroQFT.HankelPacket
public import NonzeroQFT.HankelGram
public import NonzeroQFT.HankelSpectrumMonotone

/-! Positivity of all delayed Hankel forms of a translated positive-half polynomial. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

/-- Every finite Hankel form of the real-time polynomial autocorrelation is real and
positive, including an arbitrary nonnegative delay. The shift by half the delay keeps
all test polynomials on the positive side of the same native mirror. -/
theorem shifted_hankel_polynomial (μ : FieldLaw) (m : FieldMirror) {v : Point 2}
    (hv : IsForwardNormal m v) (ht : TranslationInvariantMoments μ)
    (hrp : HasPolynomialMirrorPositivity μ m.level m.reflect)
    (hI : ∀ (l : ℕ) (f : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j x, m.level x ≤ 0 → f i j x = 0)
    {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ r, 0 ≤ s r) (d : ι → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    let q := ∑ r, ∑ u, (d r : ℂ) * (d u : ℂ) * translatedPolynomialKernel μ m v c f (τ + s r + s u)
    q.im = 0 ∧ 0 ≤ q.re := by
  let t (r : ι) := τ/2 + s r
  let F (r : ι) (i : Fin k) (j : Fin (n i)) := shiftProbe (t r • v) (f i j)
  have hF (r : ι) (i : Fin k) (j : Fin (n i)) (x : Point 2) (hx : m.level x ≤ 0) : F r i j x = 0 :=
    hf i j _ (hv.forward (t r) (add_nonneg (div_nonneg hτ (by norm_num)) (hs r)) x hx)
  have hsum (r u : ι) :
      translatedPolynomialKernel μ m v c f (τ + s r + s u) =
        ∑ i, ∑ j, star (c i) * c j *
          (mixedMoment μ (Fin.append (fun l => m.reflectTest (F r i l)) (F u j)) : ℂ) := by
    have he : τ + s r + s u = t r + t u := by dsimp [t]; ring
    rw [he, translatedPolynomialKernel, mirrorPolynomialPair_eq_sum μ hI]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mixedMoment_reflect_shift_append ht m hv.reflected (f i) (f j) (t r) (t u)]
  dsimp only
  simp_rw [hsum]
  exact hrp.gram m hI c d F hF

/-- Sampling the real part of the polynomial kernel at a fixed time step satisfies
all discrete shifted Hausdorff positivity inequalities. -/
theorem hankelPositive_translatedPolynomialKernel (μ : FieldLaw) (m : FieldMirror) {v : Point 2}
    (hv : IsForwardNormal m v) (ht : TranslationInvariantMoments μ)
    (hrp : HasPolynomialMirrorPositivity μ m.level m.reflect)
    (hI : ∀ (l : ℕ) (f : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j x, m.level x ≤ 0 → f i j x = 0)
    (step : ℝ) (hstep : 0 ≤ step) :
    HankelPositive (fun i : ℕ => (translatedPolynomialKernel μ m v c f (i * step)).re) := by
  intro ι _ s d b
  have hh := (shifted_hankel_polynomial μ m hv ht hrp hI c f hf (fun r => (s r : ℝ) * step)
    (fun r => mul_nonneg (Nat.cast_nonneg _) hstep) d ((b : ℝ) * step)
    (mul_nonneg (Nat.cast_nonneg b) hstep)).2
  simpa [Nat.cast_add, add_mul, Complex.mul_re, Complex.mul_im] using hh

/-- On the nonnegative real axis the scalar autocorrelation is real and nonnegative. -/
theorem translatedPolynomialKernel_real_nonnegative (μ : FieldLaw) (m : FieldMirror) {v : Point 2}
    (hv : IsForwardNormal m v) (ht : TranslationInvariantMoments μ)
    (hrp : HasPolynomialMirrorPositivity μ m.level m.reflect)
    (hI : ∀ (l : ℕ) (f : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j x, m.level x ≤ 0 → f i j x = 0) {t : ℝ} (ht0 : 0 ≤ t) :
    (translatedPolynomialKernel μ m v c f t).im = 0 ∧ 0 ≤ (translatedPolynomialKernel μ m v c f t).re := by
  simpa using shifted_hankel_polynomial μ m hv ht hrp hI c f hf (fun _ : Unit => 0)
    (fun _ => le_rfl) (fun _ => 1) t ht0

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
