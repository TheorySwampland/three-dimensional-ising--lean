module

public import StressTensor.IsingIII.WardCharge.Observable.Flow.Extension.Pair
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
import StressTensor.IsingIII.WardCharge.Observable.Extension.Limit
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.NormNum

/-! Extend an infinitesimal identity along a local flow to arbitrary
integrable readings. The scalar time runs along the first axis of the
parameter ball used by the uniform differentiation theorem. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField localField_le)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ r δ : ℝ}
    {F G Z : TemperedField → ℝ}

open Extension
open UniqueCFT.Coupling (measurable_eval)

private theorem time_lt {x : Point 2} (hx : radius x < 2*δ / 2) : |x 0| < δ := by
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hx
  rw [← Real.sqrt_sq_eq_abs]
  exact lt_of_le_of_lt (Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ _))) hx

private theorem along_axis (x : Point 2) (f : ℝ → ℝ) (a : ℝ) :
    HasDerivAt (fun s : ℝ => f ((x + s • (Pi.single 0 1 : Point 2)) 0)) a 0 ↔
      HasDerivAt f a (x 0) := by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  constructor
  · intro h
    have hd := HasDerivAt.comp_sub_const (x 0) (x 0) (f := fun s => f (x 0 + s))
      (show HasDerivAt _ a (x 0 - x 0) by rw [sub_self]; exact h)
    simpa only [add_sub_cancel] using hd
  · intro h
    exact HasDerivAt.comp_const_add (x 0) 0 (by rw [add_zero]; exact h)

private def interior (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r)
    (P : ℝ → TemperedField → TemperedField)
    (hp : ∀ t, |t| < δ → Measurable[localField (inside (2*r)), localField (inside r)] (P t))
    (hm : ∀ t, |t| < δ → ∀ E : Set TemperedField, MeasurableSet[localField (inside r)] E →
      μ.toMeasure (P t ⁻¹' E) = μ.toMeasure E)
    (hG : Measurable[localField (outside (4*r))] G) (hg : Integrable G μ.toMeasure) :
    Slice μ (inside r) (2*δ) where
  eval := {
    toFun := fun F x φ => F (P (x 0) φ) * G φ
    map_add' := by
      intro F H
      funext x φ
      simp only [Pi.add_apply, add_mul]
    map_smul' := by
      intro a F
      funext x φ
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc] }
  control := by
    obtain ⟨D, _, hD⟩ := exists_flow_pair_bound h hr P hp hm
    refine ⟨D * (∫ φ, |G φ| ∂μ.toMeasure), fun F hF hf x hx => ?_⟩
    obtain ⟨hi,hb⟩ := hD F G hF hG hf hg _ (time_lt hx)
    exact ⟨hi, hb.trans_eq (mul_right_comm _ _ _)⟩

private def exterior (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r)
    (P : ℝ → TemperedField → TemperedField)
    (hp : ∀ t, |t| < δ → Measurable[localField (inside (2*r)), localField (inside r)] (P t))
    (hm : ∀ t, |t| < δ → ∀ E : Set TemperedField, MeasurableSet[localField (inside r)] E →
      μ.toMeasure (P t ⁻¹' E) = μ.toMeasure E)
    (hF : Measurable[localField (inside r)] F) (hf : Integrable F μ.toMeasure) :
    Slice μ (outside (4*r)) (2*δ) where
  eval := {
    toFun := fun G x φ => F (P (x 0) φ) * G φ
    map_add' := by
      intro G H
      funext x φ
      simp only [Pi.add_apply, mul_add]
    map_smul' := by
      intro a G
      funext x φ
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact mul_left_comm _ _ _ }
  control := by
    obtain ⟨D, _, hD⟩ := exists_flow_pair_bound h hr P hp hm
    exact ⟨D * (∫ φ, |F φ| ∂μ.toMeasure), fun G hG hg _ hx => hD F G hF hG hf hg _ (time_lt hx)⟩


/-- Extend a single bounded response from mixed magnetic products to all
integrable interior and exterior observations throughout the interval. -/
theorem weak_of_polynomial (h : IsMagneticCFTLimit ν z μ R Δ) {r δ : ℝ} (hr : 0 < r)
    (P : ℝ → TemperedField → TemperedField)
    (hp : ∀ t, |t| < δ → Measurable[localField (inside (2*r)), localField (inside r)] (P t))
    (hm : ∀ t, |t| < δ → ∀ E : Set TemperedField, MeasurableSet[localField (inside r)] E →
      μ.toMeasure (P t ⁻¹' E) = μ.toMeasure E)
    (Z : TemperedField → ℝ) (hZ : Measurable Z) {B : ℝ} (hb : ∀ φ, |Z φ| ≤ B)
    (hd : ∀ (n m : ℕ) (f : Fin n → RealTest) (g : Fin m → RealTest),
      IsCompactFamily f → IsCompactFamily g →
      (∀ i, tsupport ⇑(f i) ⊆ inside r) → (∀ i, tsupport ⇑(g i) ⊆ outside (4*r)) →
      ∀ t : ℝ, |t| < δ →
      HasDerivAt (fun s : ℝ => ∫ φ, (∏ i, P s φ (f i)) *
        (∏ i, φ (g i)) ∂μ.toMeasure)
        (∫ φ, (∏ i, P t φ (f i)) * Z φ * (∏ i, φ (g i)) ∂μ.toMeasure) t) :
    ∀ F G : TemperedField → ℝ,
      Measurable[localField (inside r)] F → Measurable[localField (outside (4*r))] G →
      Integrable F μ.toMeasure → Integrable G μ.toMeasure →
      ∀ t : ℝ, |t| < δ →
      Integrable (fun φ => F (P t φ) * G φ) μ.toMeasure ∧
      Integrable (fun φ => F (P t φ) * Z φ * G φ) μ.toMeasure ∧
      HasDerivAt (fun s : ℝ => ∫ φ, F (P s φ) * G φ ∂μ.toMeasure)
        (∫ φ, F (P t φ) * Z φ * G φ ∂μ.toMeasure) t := by
  intro F G hF hG hf hg
  let S := interior h hr P hp hm hG hg
  let e : Point 2 := Pi.single 0 1
  have hw : Response S (S.weighted hZ hb) e F := by
    refine response_of_products h (inside_open _) S (S.weighted hZ hb) e ?_ hF hf
    intro n f hc hsup
    have hf' : Measurable[localField (inside r)] (fun φ : TemperedField => ∏ i, φ (f i)) :=
      Finset.measurable_fun_prod _ fun i _ => measurable_eval (hc i) (hsup i)
    let E := exterior h hr P hp hm hf' (h.1.2 n f).1
    change Response E (E.weighted hZ hb) e G
    refine response_of_products h (outside_open _) E (E.weighted hZ hb) e ?_ hG hg
    intro m g hc' hv x hx
    have ht := hd n m f g hc hc' hsup hv _ (time_lt hx)
    refine ((along_axis x _ _).mpr ht).congr_deriv ?_
    exact integral_congr_ae (Eventually.of_forall fun φ =>
      mul_right_comm (∏ i, P (x 0) φ (f i)) (Z φ) (∏ i, φ (g i)))
  intro t ht
  let x : Point 2 := Pi.single 0 t
  have hx : radius x < 2*δ / 2 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    simpa only [show radius x = |t| by
      norm_num [radius, x, Pi.single_apply, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]] using ht
  have he : x 0 = t := Pi.single_eq_same _ _
  rw [← he]
  have heq : (fun φ => F (P (x 0) φ) * Z φ * G φ) = (S.weighted hZ hb).eval F x := by
    funext φ
    exact mul_right_comm _ _ _
  refine ⟨S.integrable hF hf hx, ?_, ?_⟩
  · exact ((S.weighted hZ hb).integrable hF hf hx).congr
      (Eventually.of_forall fun φ => (congrFun heq φ).symm)
  · refine (along_axis x _ _).mp ((hw x hx).congr_deriv ?_)
    exact integral_congr_ae (Eventually.of_forall fun φ => (congrFun heq φ).symm)

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
