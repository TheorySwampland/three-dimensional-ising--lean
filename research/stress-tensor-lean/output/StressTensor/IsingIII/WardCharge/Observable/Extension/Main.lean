module

public import StressTensor.IsingIII.WardCharge.Observable.Reading
public import StressTensor.IsingIII.WardCharge.Observable.Extension.Shift
import StressTensor.IsingIII.WardCharge.Observable.Extension.Limit

/-! First extend the weak translation identity in the exterior variable.
Then fix this arbitrary exterior reading and extend in the interior one.
The two extensions share the same bound on every allowed translation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField localField_le shift)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

open UniqueCFT.Coupling (measurable_eval)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ r : ℝ} {U : Set (Point 2)}
    {F G Z : TemperedField → ℝ} {x : Point 2}

namespace Extension

private def interior (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r)
    (hG : Measurable[localField (outside (4*r))] G) (hg : Integrable G μ.toMeasure) :
    Slice μ (inside r) r where
  eval := {
    toFun := fun F x φ => F (shift x φ) * G φ
    map_add' := by
      intro F H
      funext x φ
      simp only [Pi.add_apply, add_mul]
    map_smul' := by
      intro a F
      funext x φ
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc] }
  control := by
    obtain ⟨D, _, hD⟩ := exists_shifted_pair_bound h hr
    refine ⟨D * (∫ φ, |G φ| ∂μ.toMeasure), fun F hF hf x hx => ?_⟩
    obtain ⟨hi,hb⟩ := hD F G hF hG hf hg x hx
    exact ⟨hi, hb.trans_eq (mul_right_comm _ _ _)⟩

private def exterior (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r)
    (hF : Measurable[localField (inside r)] F) (hf : Integrable F μ.toMeasure) :
    Slice μ (outside (4*r)) r where
  eval := {
    toFun := fun G x φ => F (shift x φ) * G φ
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
    obtain ⟨D, _, hD⟩ := exists_shifted_pair_bound h hr
    exact ⟨D * (∫ φ, |F φ| ∂μ.toMeasure), fun G hG hg x => hD F G hF hG hf hg x⟩

end Extension

open Extension

/-- Extend a single bounded response from all mixed magnetic products
to arbitrary integrable interior and exterior observations. -/
theorem weakTranslation_of_polynomial (h : IsMagneticCFTLimit ν z μ R Δ) {r : ℝ} (hr : 0 < r)
    (v : Point 2) (Z : TemperedField → ℝ) (hZ : Measurable Z) {B : ℝ} (hb : ∀ φ, |Z φ| ≤ B)
    (hp : ∀ (n m : ℕ) (f : Fin n → RealTest) (g : Fin m → RealTest),
      IsCompactFamily f → IsCompactFamily g →
      (∀ i, tsupport ⇑(f i) ⊆ inside r) → (∀ i, tsupport ⇑(g i) ⊆ outside (4*r)) →
      ∀ x : Point 2, radius x < r/2 →
      HasDerivAt (fun t : ℝ => ∫ φ, (∏ i, shift (x + t • v) φ (f i)) *
        (∏ i, φ (g i)) ∂μ.toMeasure)
        (∫ φ, (∏ i, shift x φ (f i)) * Z φ * (∏ i, φ (g i)) ∂μ.toMeasure) 0) :
    Reading.WeakTranslation μ r v Z := by
  intro F G hF hG hf hg
  let S := interior h hr hG hg
  have hd : Response S (S.weighted hZ hb) v F := by
    refine response_of_products h (inside_open _) S (S.weighted hZ hb) v ?_ hF hf
    intro n f hc hsup
    have hm : Measurable[localField (inside r)] (fun φ : TemperedField => ∏ i, φ (f i)) :=
      Finset.measurable_fun_prod _ fun i _ => measurable_eval (hc i) (hsup i)
    let E := exterior h hr hm (h.1.2 n f).1
    change Response E (E.weighted hZ hb) v G
    refine response_of_products h (outside_open _) E (E.weighted hZ hb) v ?_ hG hg
    intro m g hd hv x hx
    refine (hp n m f g hc hd hsup hv x hx).congr_deriv ?_
    exact integral_congr_ae (Eventually.of_forall fun φ =>
      mul_right_comm (∏ i, shift x φ (f i)) (Z φ) (∏ i, φ (g i)))
  intro x hx
  have he : (fun φ => F (shift x φ) * Z φ * G φ) = (S.weighted hZ hb).eval F x := by
    funext φ
    exact mul_right_comm _ _ _
  refine ⟨S.integrable hF hf hx, ?_, ?_⟩
  · exact ((S.weighted hZ hb).integrable hF hf hx).congr
      (Eventually.of_forall fun φ => (congrFun he φ).symm)
  · refine (hd x hx).congr_deriv ?_
    exact integral_congr_ae (Eventually.of_forall fun φ => (congrFun he φ).symm)

end StressTensor.IsingIII.WardCharge.Observable
end
