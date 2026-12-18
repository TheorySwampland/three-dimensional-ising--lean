module

public import StressTensor.Contact.Prediction
public import StressTensor.Contact.Window
public import StressTensor.Agreement.CutExpansion
import StressTensor.Reflection.Translate
import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! One fixed stress site, all magnetic tuples. Moving the origin does
not change the bubble controlling their joint squared mass. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Agreement
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius axialCorrelation)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {a ρ D M : ℝ} {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

theorem exterior_reading (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (ha : 0 < a) (A : Tensor) (o : Site) (q : Fin m → Site)
    (h : locate a (o,q) ∈ outside ρ) :
    latticeMoment ν z ℓ a ![o] q ![A] =
      ((z a : ℝ)^m / a^3) * ∫ σ, templatePrediction ν ℓ A ⌈ρ/a⌉₊ σ *
        spinWord (fun i => q i - o) σ ∂ν.val.toMeasure := by
  let p := fun i => q i - o
  have hu : ∀ t ∈ Finset.univ.image p, ⌈ρ / a⌉₊ ≤ latticeRadius t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀' ha, ← UniqueCFT.Observation.site_distance ha, dist_eq_norm]
    exact h i
  have ht := lattice_moment_translate ν z ℓ a ![0] p ![A] o
  have hp : (fun i => p i + o) = q := by funext i; simp [p]
  have ho : (fun i => (![0] : Fin 1 → Site) i + o) = ![o] := by
    funext i
    rw [Subsingleton.elim i 0]
    simp
  rw [hp,ho] at ht
  rw [ht, prediction_transfer ν ℓ A _ hu
    (spinWord_local (x := p) (fun i => Finset.mem_image_of_mem p (Finset.mem_univ i)))]
  simp only [latticeMoment, Fin.prod_univ_one, Matrix.cons_val_zero, Finset.prod_mul_distrib,
    Fin.prod_const, spinWord, contract_comm A]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  ring

theorem cutTable_sq (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (ha : 0 < a) (hf : ∀ i y, |f i y| ≤ M) (o : Site) (q : Fin m → Site) :
    cutTable ν z ℓ H f ρ a (o,q) ^ 2 ≤
      (((z a : ℝ)^m / a^3)^2 * (M^m)^2) *
        (∫ σ, templatePrediction ν ℓ (H (latticePoint a o)) ⌈ρ / a⌉₊ σ *
          spinWord (fun i => q i - o) σ ∂ν.val.toMeasure)^2 := by
  by_cases h : ∀ i, ρ ≤ ‖latticePoint a (q i) - latticePoint a o‖
  · rw [cutTable, ite_eq_left h, table,
      exterior_reading ν z ℓ ha _ o q h, mul_pow, mul_pow, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs, Finset.abs_prod, ← show (∏ _i : Fin m, M) = M ^ m from Fin.prod_const m M]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hf i _)) _
  rw [cutTable, ite_eq_right h, zero_pow
    (by decide : 2 ≠ 0)]
  positivity

/-- The energy cost a⁻⁶ is paid by predicting to radius ceil(ρ/a). -/
theorem PredictionBound.physical (hb : PredictionBound ν ℓ) (hr : 0 < ρ)
    (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (a : ℝ), 0 < a → ∀ A : Tensor, (∀ i j, |A i j| ≤ M) →
      (∫ σ, (templatePrediction ν ℓ A ⌈ρ/a⌉₊ σ)^2 ∂ν.val.toMeasure) ≤ C * (a^3)^2 := by
  obtain ⟨K,hK,hb⟩ := hb
  refine ⟨(K * M^2 + 1) / ρ^6, by positivity, ?_⟩
  intro a ha A hA
  have hle : ρ/a ≤ max 1 (⌈ρ/a⌉₊ : ℝ) := (Nat.le_ceil _).trans (le_max_right _ _)
  refine (hb _ M hM A hA).trans ?_
  calc
    _ ≤ (K * M^2 + 1) / (ρ/a)^6 :=
      div_le_div₀ (by positivity) (le_add_of_nonneg_right zero_le_one) (by positivity)
        (pow_le_pow_left₀ (by positivity) hle 6)
    _ = _ := by rw [div_pow]; field_simp

/-- Uniform in the position o of the stress site. -/
theorem row_estimate {V : Type} [Fintype V] {x : V → Site} (hw : Window ν D a x)
    (z : ℝ → NormalizationFactor) (hf : ∀ i y, |f i y| ≤ M) (o : Site)
    {C : ℝ} (hp : (∫ σ, (templatePrediction ν ℓ (H (latticePoint a o)) ⌈ρ/a⌉₊ σ)^2
      ∂ν.val.toMeasure) ≤ C * (a^3)^2)
    (hz : (z a : ℝ)^2 * axialCorrelation ν ⌊1/a⌋₊ ≤ 2) :
    (∑ q : Fin m → V, (a^3)^m * cutTable ν z ℓ H f ρ a (o,x ∘ q)^2) ≤
      C * (M^m)^2 * wickCost m * (D * 2)^m := by
  have ha := hw.mesh
  have hd := hw.positive
  have hq := UniqueCFT.Overlap.axial_pos ν (1/a)
  have hwc := wickCost_nonneg m
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((integral_nonneg fun _ => sq_nonneg _).trans hp) (by positivity)
  have hP := prediction_support ν ℓ (H (latticePoint a o)) ⌈ρ/a⌉₊
    (Nat.succ_pos _) (Nat.le_succ _)
  have hrow := (hw.translate o).magnetic m hP
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (s := Finset.univ) (fun q => fun _ => cutTable_sq ν z ℓ ha hf o (x ∘ q))) (by positivity)).trans ?_
  rw [← Finset.mul_sum]
  have hrow' := hrow.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow' (by positivity))
    (by positivity)).trans ?_
  calc
    _ = C * (M^m)^2 * wickCost m * (D * ((z a : ℝ)^2 * axialCorrelation ν ⌊1/a⌋₊))^m := by
      simp only [div_pow, one_div, mul_pow, inv_pow, ← pow_mul, Nat.mul_comm m 2]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hz hd.le) _) (by positivity)

end StressTensor.Contact
end
