module

public import NonzeroQFT.HankelPacket

/-! Uniform bounds for the translated polynomial kernel. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

private theorem norm_mixedMoment_append_le (μ : FieldLaw)
    (hI : ∀ (r : ℕ) (h : Fin r → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (h i)) μ.toMeasure)
    {n m : ℕ} (g : Fin n → RealTest) (f : Fin m → RealTest) :
    ‖mixedMoment μ (Fin.append g f)‖ ≤
      mixedMoment μ (Fin.append g g) + mixedMoment μ (Fin.append f f) := by
  unfold mixedMoment
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add (hI _ (Fin.append g g)) (hI _ (Fin.append f f))]
  apply integral_mono (hI _ (Fin.append g f)).norm
    ((hI _ (Fin.append g g)).add (hI _ (Fin.append f f)))
  intro ω
  simp only [Pi.add_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Real.norm_eq_abs, abs_mul]
  generalize (∏ i, ω (g i)) = x, (∏ i, ω (f i)) = y
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y, sq_nonneg x, sq_nonneg y]

/-- Translation invariance of mixed moments bounds the polynomial kernel uniformly in the shift. -/
theorem exists_bound_translatedPolynomialKernel {μ : FieldLaw}
    (hT : TranslationInvariantMoments μ)
    (hI : ∀ (r : ℕ) (h : Fin r → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (h i)) μ.toMeasure)
    (m : FieldMirror) (v : Point 2) {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest) :
    ∃ B : ℝ, ∀ t : ℝ, ‖translatedPolynomialKernel μ m v c f t‖ ≤ B := by
  let g (i : Fin k) (l : Fin (n i)) := m.reflectTest (f i l)
  let bound (i j : Fin k) := ‖star (c i) * c j‖ *
    (mixedMoment μ (Fin.append (g i) (g i)) + mixedMoment μ (Fin.append (f j) (f j)))
  refine ⟨∑ i, ∑ j, bound i j, fun t => ?_⟩
  let shifted (j : Fin k) (l : Fin (n j)) := shiftProbe (t • v) (f j l)
  have hshift (j : Fin k) :
      mixedMoment μ (Fin.append (shifted j) (shifted j)) =
        mixedMoment μ (Fin.append (f j) (f j)) := by
    rw [← hT _ (Fin.append (f j) (f j)) (t • v)]
    congr 1
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;>
      simp only [shifted, Fin.append_left, Fin.append_right]
  change ‖mirrorPolynomialPair μ c shifted g‖ ≤ _
  rw [mirrorPolynomialPair_eq_sum μ hI]
  refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_mul, Complex.norm_real]
  have hij := norm_mixedMoment_append_le μ hI (g i) (shifted j)
  rw [hshift j] at hij
  exact mul_le_mul_of_nonneg_left hij (norm_nonneg _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
