module

public import NonzeroQFT.SelectionMoment
public import NonzeroQFT.SelectionGibbs
public import NonzeroQFT.SelectionInput
public import NonzeroQFT.MomentCutoff
public import NonzeroQFT.InsertionFiniteWick

/-! Signed multilinear Wick domination for compactly supported smearings of the
actual field law, the form used for the insertion chains in §7 of the rotation audit. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

private theorem normalizedMagnetization_eq_sum {ν : CriticalState} (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) (σ : SpinConfiguration) {f : RealTest}
    (S : Finset Site) (hs : ∀ x ∉ S, f (latticePoint a x) = 0) :
    normalizedMagnetization ν.val p a σ f = ∑ v : S,
      ((normalization ν.val p a)⁻¹ * a ^ 3 * f (latticePoint a v)) * spinValue σ v := by
  change (normalization ν.val p a)⁻¹ * rawMagnetization a σ f = _
  rw [rawMagnetization_apply_eq_tsum ha, tsum_eq_sum (s := S) (fun x hx => by rw [hs x hx, mul_zero]),
    Finset.mul_sum, Finset.sum_coe_sort S (fun x => (normalization ν.val p a)⁻¹ * a ^ 3 *
      f (latticePoint a x) * spinValue σ x)]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem integral_normalized_field_map {ν : CriticalState} (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {g : TemperedField → ℝ} (hg : Continuous g) :
    ∫ ω, g ω ∂(probeFieldLaw ν.val p a).toMeasure =
      ∫ σ, g (normalizedMagnetization ν.val p a σ) ∂ν.val.toMeasure := by
  have hc : Continuous (normalizedMagnetization ν.val p a) :=
    (continuous_const_smul (normalization ν.val p a)⁻¹).comp (continuous_rawMagnetization ha)
  rw [probeFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hc.measurable.aemeasurable hg.measurable.aestronglyMeasurable]

private theorem labelled_spin_mesh_wick (ν : CriticalState) (p : NormalizationProbe) {a : ℝ}
    (ha : 0 < a) (k : ℕ) (f F : Fin k × Fin 2 → RealTest)
    (hc : ∀ i, HasCompactSupport (F i)) (habs : ∀ i x, |f i x| ≤ F i x) :
    |∫ ω, ∏ i, ω (f i) ∂(probeFieldLaw ν.val p a).toMeasure| ≤
      ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∑ π : Equiv.Perm (Fin k × Fin 2),
        ∏ l : Fin k, ∫ ω, ω (F (π (l, 0))) * ω (F (π (l, 1)))
          ∂(probeFieldLaw ν.val p a).toMeasure := by
  classical
  choose R hR using fun i => exists_box_of_hasCompactSupport ha (hc i)
  let S := Finset.univ.biUnion (fun i => box (R i))
  have hS (i : Fin k × Fin 2) (x : Site) (hx : x ∉ S) : F i (latticePoint a x) = 0 :=
    hR i x fun h => hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
  have hSf (i : Fin k × Fin 2) (x : Site) (hx : x ∉ S) : f i (latticePoint a x) = 0 :=
    abs_nonpos_iff.mp ((habs i _).trans_eq (hS i x hx))
  let c := (normalization ν.val p a)⁻¹ * a ^ 3
  have hcn : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pow_nonneg ha.le _)
  let w (i : Fin k × Fin 2) (x : S) := c * f i (latticePoint a x)
  let W (i : Fin k × Fin 2) (x : S) := c * F i (latticePoint a x)
  have hw (i : Fin k × Fin 2) (x : S) : |w i x| ≤ W i x := by
    dsimp only [w, W]
    rw [abs_mul, abs_of_nonneg hcn]
    exact mul_le_mul_of_nonneg_left (habs i _) hcn
  have hf (σ : SpinConfiguration) (i) : normalizedMagnetization ν.val p a σ (f i) =
      ∑ v : S, w i v * spinValue σ v := normalizedMagnetization_eq_sum p ha σ S (hSf i)
  have hF (σ : SpinConfiguration) (i) : normalizedMagnetization ν.val p a σ (F i) =
      ∑ v : S, W i v * spinValue σ v := normalizedMagnetization_eq_sum p ha σ S (hS i)
  have hpair (i j : Fin k × Fin 2) :
      (∫ ω, ω (F i) * ω (F j) ∂(probeFieldLaw ν.val p a).toMeasure) =
        ∫ σ, (∑ v : S, W i v * spinValue σ v) * (∑ v : S, W j v * spinValue σ v)
          ∂ν.val.toMeasure := by
    rw [integral_normalized_field_map (ν := ν) p ha (g := fun ω => ω (F i) * ω (F j))
      ((continuous_eval_const (F i)).mul (continuous_eval_const (F j)))]
    simp only [hF]
  rw [integral_normalized_field_map (ν := ν) p ha (g := fun ω => ∏ i, ω (f i))
    (continuous_finsetProd Finset.univ (fun i _ => continuous_eval_const (f i)))]
  simp only [hf, hpair]
  exact ν.abs_integral_prod_spin_smear_le_wick k Subtype.val w W hw

/-- All compact test families in a moment-convergent positive mesh sequence obey
the labelled Wick bound with the limiting two-point functions. Signed tests are
allowed with a separate pointwise envelope for each label. -/
theorem ProbeMomentsConverge.abs_integral_prod_le_wick {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (hm : ProbeMomentsConverge ν.val p a μ)
    (ha : ∀ j, 0 < a j) (k : ℕ) (f F : Fin k × Fin 2 → RealTest)
    (hc : ∀ i, HasCompactSupport (F i)) (habs : ∀ i x, |f i x| ≤ F i x) :
    |∫ ω, ∏ i, ω (f i) ∂μ.toMeasure| ≤
      ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∑ π : Equiv.Perm (Fin k × Fin 2),
        ∏ l : Fin k, ∫ ω, ω (F (π (l, 0))) * ω (F (π (l, 1))) ∂μ.toMeasure := by
  let e : Fin (k * 2) ≃ Fin k × Fin 2 := finProdFinEquiv.symm
  have hprod (η : FieldLaw) :
      mixedMoment η (f ∘ e) = ∫ ω, ∏ i, ω (f i) ∂η.toMeasure :=
    integral_congr_ae (.of_forall fun ω => e.prod_comp (fun i => ω (f i)))
  have hmain := (hm _ (f ∘ e)).2.2
  simp only [hprod] at hmain
  have hpair (i j : Fin k × Fin 2) :
      Tendsto (fun n => ∫ ω, ω (F i) * ω (F j) ∂(probeFieldLaw ν.val p (a n)).toMeasure)
        atTop (𝓝 (∫ ω, ω (F i) * ω (F j) ∂μ.toMeasure)) := by
    simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using (hm 2 ![F i, F j]).2.2
  exact le_of_tendsto_of_tendsto hmain.abs (tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun π _ => tendsto_finsetProd _ fun l _ => hpair _ _))
    (.of_forall fun j => labelled_spin_mesh_wick ν p (ha j) k f F hc habs)

/-- Nonnegative compact smearings have nonnegative covariance in the same limit law. -/
theorem ProbeMomentsConverge.integral_mul_nonneg {ν : CriticalState} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (hm : ProbeMomentsConverge ν.val p a μ) (ha : ∀ j, 0 < a j)
    (f g : RealTest) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) : 0 ≤ ∫ ω, ω f * ω g ∂μ.toMeasure := by
  apply ge_of_tendsto' (show Tendsto (fun n => ∫ ω, ω f * ω g ∂(probeFieldLaw ν.val p (a n)).toMeasure)
    atTop (𝓝 (∫ ω, ω f * ω g ∂μ.toMeasure)) from by
      simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] using (hm 2 ![f,g]).2.2)
  intro n
  rw [probeFieldLaw_product_integral ν p (isMagnetizationAtMesh (ha n))]
  apply mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
  simpa using rawMagnetization_product_sum_le (ha n) (isMagnetizationAtMesh (ha n))
    (spinCorrelation ν) ν.correlate ν.spinCorrelation_nonneg hfc hgc hf hg ∅ ∅

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
