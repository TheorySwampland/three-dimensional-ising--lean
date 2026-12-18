module

public import StressTensor.Unit.Reading
public import StressTensor.Mirror.ShellRatio
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionSupport
import NonzeroQFT.BalancedSusceptibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The magnetic exterior probe is a finite spin cylinder. Its second
moment stays bounded on the full mesh by the actual field-limit hypothesis.
Translation to a moving center preserves the bound exactly. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing
open StressTensor.Mirror
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_cast
  mem_box_iff_latticeRadius_le exists_box_of_hasCompactSupport rawMagnetization_apply_eq_tsum)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Topology

variable {m : ℕ} {R : ℝ} {z : ℝ → NormalizationFactor}
    {f : Fin m → RealTest} {ν : CriticalState} {μ : FieldLaw}

theorem norm_location (hR : 0 < R) (x : Site) :
    ‖latticePoint R⁻¹ x‖ = (latticeRadius x : ℝ) / R := by
  have he : latticePoint R⁻¹ x = R⁻¹ • latticePoint 1 x := by funext i; simp [latticePoint]
  rw [he, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, div_eq_inv_mul]
  exact congrArg (R⁻¹ * ·) (latticeRadius_cast x).symm

theorem central_site (hR : 0 < R) {x : Site} (hx : ‖latticePoint R⁻¹ x‖ < 1 / 8) :
    x ∈ box ⌊R⌋₊ := by
  have hb := (norm_location hR x).symm.trans_lt hx
  exact mem_box_iff_latticeRadius_le.mpr
    (Nat.le_floor (by linarith only [(div_lt_iff₀ hR).mp hb, hR]))

theorem magnetic_outer (z : ℝ → NormalizationFactor) (hR : 0 < R)
    (hf : IsCompactFamily f)
    (ho : ∀ i, ∀ y ∈ tsupport (f i : Point 2 → ℝ), 1 / 2 < ‖y‖) :
    ∃ T : Finset Site, SpinLocal T (magnetic z f R) ∧
      ∀ y ∈ T, 1 / 2 < ‖latticePoint R⁻¹ y‖ := by
  classical
  choose n hn using fun i => exists_box_of_hasCompactSupport (inv_pos.mpr hR) (hf i)
  let S := Finset.univ.biUnion fun i => box (n i)
  refine ⟨S.filter (fun y => 1 / 2 < ‖latticePoint R⁻¹ y‖), ?_,
    fun _ h => (Finset.mem_filter.mp h).2⟩
  intro σ σ' h
  refine Finset.prod_congr rfl fun i hi => congrArg ((z R⁻¹ : ℝ) * ·) ?_
  have e (τ : SpinConfiguration) : rawMagnetization R⁻¹ τ (f i) =
      ∑' y, (R⁻¹) ^ 3 * spinValue τ y * f i (latticePoint R⁻¹ y) :=
    rawMagnetization_apply_eq_tsum (inv_pos.mpr hR) τ (f i)
  rw [e, e]
  refine tsum_congr fun y => ?_
  by_cases hy : f i (latticePoint R⁻¹ y) = 0
  · rw [hy, mul_zero, mul_zero]
  have hs : y ∈ S := Finset.mem_biUnion.mpr ⟨i, hi, by_contra fun hu => hy (hn i y hu)⟩
  have hh := h y (Finset.mem_filter.mpr ⟨hs, ho i _ (subset_tsupport _ hy)⟩)
  rw [spinValue, spinValue, hh]

theorem translated_outer (hR : 0 < R) {x : Site} (hx : ‖latticePoint R⁻¹ x‖ < 1 / 8)
    {T : Finset Site} (ho : ∀ y ∈ T, 1 / 2 < ‖latticePoint R⁻¹ y‖) :
    ∀ y ∈ translate (-x) T, ⌊R / 4⌋₊ < latticeRadius y := by
  intro y hy
  have he : y + x ∈ T := by simpa only [sub_neg_eq_add] using mem_translate.mp hy
  have hp := ho _ he
  have hsum : latticePoint R⁻¹ (y + x) = latticePoint R⁻¹ y + latticePoint R⁻¹ x := by
    funext i
    simp [latticePoint, mul_add]
  rw [hsum] at hp
  have hu := hp.trans_le (norm_add_le _ _)
  rw [norm_location hR y] at hu
  apply Nat.floor_lt (by positivity : 0 ≤ R / 4) |>.mpr
  have hq : 1 / 4 < (latticeRadius y : ℝ) / R := by linarith only [hu, hx]
  linarith only [(lt_div_iff₀ hR).mp hq]

theorem magnetic_square (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (f : Fin m → RealTest) (h : IsMagnetizationAtMesh R⁻¹) :
    (∫ σ, magnetic z f R σ ^ 2 ∂ν.val.toMeasure) =
      mixedMoment (rescaledFieldLaw ν R⁻¹ (z R⁻¹)) (Fin.append f f) := by
  have hm : Continuous (fun ω : TemperedField => ∏ i, ω (Fin.append f f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const _
  rw [mixedMoment, rescaledFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (h.measurable_smul _).aemeasurable hm.measurable.aestronglyMeasurable]
  simp only [magnetic, Fin.prod_univ_add, Fin.append_left, Fin.append_right, sq,
    smul_apply, smul_eq_mul]

theorem magnetic_bounded (h : IsFieldLimit ν (𝓝[>] 0) id z μ) (f : Fin m → RealTest) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R in atTop, ∫ σ, magnetic z f R σ ^ 2 ∂ν.val.toMeasure ≤ B ^ 2 := by
  let b := mixedMoment μ (Fin.append f f)
  have hlim : Tendsto (fun R => ∫ σ, magnetic z f R σ ^ 2 ∂ν.val.toMeasure) atTop (𝓝 b) := by
    refine (((h.2 _ (Fin.append f f)).2.2).comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
    filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually h.1.1] with R hR
    exact (magnetic_square ν z f hR).symm
  have hb := add_pos_of_nonneg_of_pos (abs_nonneg b) zero_lt_one
  refine ⟨Real.sqrt (|b| + 1), Real.sqrt_pos.mpr hb, ?_⟩
  rw [Real.sq_sqrt hb.le]
  exact hlim.eventually_le_const ((le_abs_self _).trans_lt (lt_add_one _))

theorem shifted_norm {T : Finset Site} {F : SpinConfiguration → ℝ}
    (hF : SpinLocal T F) (x : Site) :
    ‖reading ν (hF.shift x)‖ = ‖reading ν hF‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [reading_norm_sq, reading_norm_sq]
  simpa only [shiftReading, sq] using (hF.mul hF).integral_translate ν x

end StressTensor.Unit
end
