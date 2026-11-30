module

public import NonzeroQFT.HankelPacket

/-! Complex polarization of translated polynomial correlations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom MeasureTheory

/-- Reflected, translated correlation between polynomials with independent coefficient
vectors, with complex conjugation on the reflected polynomial. -/
def translatedPolynomialCrossKernel (μ : FieldLaw) (m : FieldMirror) (v : Point 2)
    {k : ℕ} {n : Fin k → ℕ} (b c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (t : ℝ) : ℂ :=
  ∑ i, ∑ j, (star (b i) * c j) * (mixedMoment μ (Fin.append
    (fun l => m.reflectTest (f i l)) (fun l => shiftProbe (t • v) (f j l))) : ℂ)

/-- Four diagonal correlations determine the cross-correlation at each real displacement. -/
theorem translatedPolynomialCrossKernel_polarization (μ : FieldLaw) (m : FieldMirror) (v : Point 2)
    (hI : ∀ (l : ℕ) (g : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (g i)) μ.toMeasure)
    {k : ℕ} {n : Fin k → ℕ} (b c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest) (t : ℝ) :
    translatedPolynomialCrossKernel μ m v b c f t =
      (translatedPolynomialKernel μ m v (b + c) f t - translatedPolynomialKernel μ m v (b - c) f t -
        Complex.I * (translatedPolynomialKernel μ m v (b + Complex.I • c) f t -
          translatedPolynomialKernel μ m v (b - Complex.I • c) f t)) / 4 := by
  apply (eq_div_iff (by norm_num : (4 : ℂ) ≠ 0)).mpr
  simp only [translatedPolynomialCrossKernel, translatedPolynomialKernel, mirrorPolynomialPair_eq_sum μ hI,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, star_add, star_sub, star_mul', Complex.star_def, Complex.conj_I]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem exists_holomorphic_crossPacket_avg_bound (μ : FieldLaw) (m : FieldMirror) (v : Point 2)
    (hI : ∀ (l : ℕ) (g : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (g i)) μ.toMeasure)
    {k : ℕ} {n : Fin k → ℕ} (f : (i : Fin k) → Fin (n i) → RealTest)
    (B : (Fin k → ℂ) → ℝ)
    (hdiag : ∀ d : Fin k → ℂ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → F t = translatedPolynomialKernel μ m v d f t) ∧
      ∀ z, 0 < z.re → ‖F z‖ ≤ B d) (b c : Fin k → ℂ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → F t = translatedPolynomialCrossKernel μ m v b c f t) ∧
      ∀ z, 0 < z.re → ‖F z‖ ≤
        (B (b + c) + B (b - c) + (B (b + Complex.I • c) + B (b - Complex.I • c))) / 4 := by
  obtain ⟨P, hP, hPt, hBP⟩ := hdiag (b + c)
  obtain ⟨Q, hQ, hQt, hBQ⟩ := hdiag (b - c)
  obtain ⟨S, hS, hSt, hBS⟩ := hdiag (b + Complex.I • c)
  obtain ⟨T, hT, hTt, hBT⟩ := hdiag (b - Complex.I • c)
  refine ⟨fun z => (P z - Q z - Complex.I * (S z - T z)) / 4,
    ((hP.sub hQ).sub ((hS.sub hT).const_mul _)).div_const _, ?_, ?_⟩
  · intro t ht
    change (P t - Q t - Complex.I * (S t - T t)) / 4 = _
    rw [hPt t ht, hQt t ht, hSt t ht, hTt t ht,
      translatedPolynomialCrossKernel_polarization μ m v hI]
  · intro z hz
    rw [norm_div, Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    grw [norm_sub_le, norm_mul, norm_sub_le, norm_sub_le]
    simp only [Complex.norm_I, one_mul]
    linarith [hBP z hz, hBQ z hz, hBS z hz, hBT z hz]

/-- Bounded holomorphic diagonal kernels give a bounded holomorphic extension of every
cross-correlation between two polynomials in the same finite family of monomials. -/
theorem exists_holomorphic_crossPacket_of_diagonal (μ : FieldLaw) (m : FieldMirror) (v : Point 2)
    (hI : ∀ (l : ℕ) (g : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (g i)) μ.toMeasure)
    {k : ℕ} {n : Fin k → ℕ} (f : (i : Fin k) → Fin (n i) → RealTest)
    (hdiag : ∀ d : Fin k → ℂ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → F t = translatedPolynomialKernel μ m v d f t) ∧
      ∃ B : ℝ, ∀ z, 0 < z.re → ‖F z‖ ≤ B) (b c : Fin k → ℂ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → F t = translatedPolynomialCrossKernel μ m v b c f t) ∧
      ∃ B : ℝ, ∀ z, 0 < z.re → ‖F z‖ ≤ B := by
  choose F hF hFt B hB using hdiag
  obtain ⟨G, hG, hGt, hbound⟩ := exists_holomorphic_crossPacket_avg_bound μ m v hI f B
    (fun d => ⟨F d, hF d, hFt d, hB d⟩) b c
  exact ⟨G, hG, hGt, _, hbound⟩

/-- The four diagonal endpoint bounds in the polarization formula sum to the two
original diagonal bounds after division by four. -/
private theorem diagonalKernel_average (μ : FieldLaw) (m : FieldMirror) (v : Point 2)
    (hI : ∀ (l : ℕ) (g : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (g i)) μ.toMeasure)
    {k : ℕ} {n : Fin k → ℕ} (b c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest) (t : ℝ) :
    let K := fun d => translatedPolynomialKernel μ m v d f t
    K (b + c) + K (b - c) + (K (b + Complex.I • c) + K (b - Complex.I • c)) = (K b + K c) * 4 := by
  dsimp only
  simp only [translatedPolynomialKernel, mirrorPolynomialPair_eq_sum μ hI,
    ← Finset.sum_add_distrib, Finset.sum_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, star_add, star_sub, star_mul', Complex.star_def, Complex.conj_I]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring_nf
  simp [Complex.I_sq]
  ring

/-- When each diagonal extension is bounded by its zero-time value, the sum of the
two original diagonal values controls the cross-correlation on the whole right half-plane. -/
theorem exists_holomorphic_crossPacket_of_diagonal_bound (μ : FieldLaw) (m : FieldMirror) (v : Point 2)
    (hI : ∀ (l : ℕ) (g : Fin l → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (g i)) μ.toMeasure)
    {k : ℕ} {n : Fin k → ℕ} (f : (i : Fin k) → Fin (n i) → RealTest)
    (hdiag : ∀ d : Fin k → ℂ, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → F t = translatedPolynomialKernel μ m v d f t) ∧
      ∀ z, 0 < z.re → ‖F z‖ ≤ (translatedPolynomialKernel μ m v d f 0).re) (b c : Fin k → ℂ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → F t = translatedPolynomialCrossKernel μ m v b c f t) ∧
      ∀ z, 0 < z.re → ‖F z‖ ≤
        (translatedPolynomialKernel μ m v b f 0).re + (translatedPolynomialKernel μ m v c f 0).re := by
  obtain ⟨F, hF, hFt, hB⟩ := exists_holomorphic_crossPacket_avg_bound μ m v hI f
    (fun d => (translatedPolynomialKernel μ m v d f 0).re) hdiag b c
  have hsum := congrArg Complex.re (diagonalKernel_average μ m v hI b c f 0)
  norm_num [Complex.add_re, Complex.mul_re] at hsum
  refine ⟨F, hF, hFt, fun z hz => (hB z hz).trans_eq ?_⟩
  exact (div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)).mpr hsum

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
