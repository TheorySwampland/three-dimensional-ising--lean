module

public import StressTensor.IsingIII.WardCharge.Observable.Representative
import StressTensor.IsingIII.WardCharge.Observable.Extension.Main
import StressTensor.IsingIII.WardCharge.Observable.Polynomial.Main
import StressTensor.IsingIII.WardCharge.Observable.Annulus.Main
import StressTensor.IsingIII.WardCharge.Surface.Geometry
import Mathlib.Tactic.Linarith

/-! One annular observable differentiates all admissible translates.
The calculation on polynomials first combines the moving and fixed
windows into a single magnetic family. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open UniqueCFT.Coupling (localField_le shift)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

variable {r : ℝ} {χ : RealTest} {Z : TemperedField → ℝ}

/-- Evaluate an annular representative against two magnetic products,
without any condition on the intersections within either family. -/
theorem read_products {H : Point 2 → Tensor} (hZ : Reading.Represents μ T r H Z)
    {n m : ℕ} {f : Fin n → RealTest} {g : Fin m → RealTest}
    (hf : IsCompactFamily f) (hg : IsCompactFamily g)
    (hu : ∀ i, tsupport ⇑(f i) ⊆ inside (2 * r))
    (hv : ∀ i, tsupport ⇑(g i) ⊆ outside (3 * r)) :
    T.smeared (n + m) H (Fin.append f g) =
      ∫ φ, (∏ i, φ (f i)) * Z φ * (∏ i, φ (g i)) ∂μ.toMeasure := by
  have hc : IsCompactFamily (Fin.append f g) := by
    intro i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hf j
    | right j => rw [Fin.append_right]; exact hg j
  have hs : ∀ i, ∀ u ∈ tsupport ⇑(Fin.append f g i), radius u ≤ 2*r ∨ 3*r ≤ radius u := by
    intro i
    cases i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact fun u h => Or.inl (show radius u < 2*r from hu j h).le
    | right j =>
      rw [Fin.append_right]
      exact fun u h => Or.inr (show 3*r < radius u from hv j h).le
  rw [← (hZ.2.2 _ _ hc hs).2]
  refine integral_congr_ae (.of_forall fun φ => ?_)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, mul_assoc]
  exact mul_left_comm _ _ _

theorem translation_of_representative (h : IsMagneticCFTLimit ν z μ R Δ)
    (hw : HasWardIdentity μ Δ T) (hr : 0 < r) (v : Point 2)
    (hc : HasCompactSupport ⇑χ) (h₁ : ∀ u, radius u ≤ 2*r → χ u = 1)
    (h₀ : ∀ u, 3*r ≤ radius u → χ u = 0)
    (hZ : Reading.Represents μ T r (strain (fun j => v j • χ)) Z) :
    Reading.WeakTranslation μ r v Z := by
  obtain ⟨B,_,hb⟩ := hZ.2.1
  have hm : Measurable Z := hZ.1.mono (localField_le _) le_rfl
  refine weakTranslation_of_polynomial h hr v Z hm hb ?_
  intro n m f g hf hg hu hv x hx
  let w : Fin 3 → RealTest := fun j => v j • χ
  have hwc : IsCompactFamily w := fun j =>
    hc.comp_left (g := fun y => v j * y) (mul_zero _)
  have hu' (i : Fin n) : tsupport ⇑((f i).compSubConstCLM ℝ x) ⊆ inside (2*r) :=
    fun _ h => shifted_inside hr hx (hu i) _ h
  have hv' (j : Fin m) : tsupport ⇑(g j) ⊆ outside (3*r) :=
    fun u h => lt_trans (by linarith only [hr] : 3*r < 4*r) (hv j h)
  refine (translation_moment h hw hf hg x v w hwc ?_ ?_).congr_deriv ?_
  · intro i y hy
    filter_upwards [(Surface.radius_continuous.tendsto y).eventually_lt_const (hu' i hy)]
      with u h j
    rw [show w j = v j • χ from rfl, smul_apply, smul_eq_mul, h₁ u h.le, mul_one]
  · intro i y hy
    filter_upwards [(Surface.radius_continuous.tendsto y).eventually_const_lt (hv' i hy)]
      with u h j
    rw [show w j = v j • χ from rfl, smul_apply, smul_eq_mul, h₀ u h.le, mul_zero]
  exact read_products hZ (fun i => (hf i).comp_homeomorph (Homeomorph.subRight x)) hg hu' hv'

theorem translation_ward (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hr : 0 < r) : Reading.TranslationWard μ T r := by
  obtain ⟨χ,hc,h₁,h₀⟩ := exists_cutoff hr
  have hi : ∀ u, radius u ≤ 2*r → χ u = 1 := fun u hu => h₁ u (by linarith)
  have ho : ∀ u, 3*r ≤ radius u → χ u = 0 := fun u hu => h₀ u (by linarith)
  refine ⟨χ,hc,hi,ho,fun v => ?_⟩
  have hw : IsCompactFamily (fun j => v j • χ) := fun j =>
    hc.comp_left (g := fun y => v j * y) (mul_zero _)
  obtain ⟨Z,hZ⟩ := annular_representative h hℓ hT hr (Ward.strain_test hw)
    (strain_support h₁ h₀ v)
  exact ⟨Z,hZ,translation_of_representative h hT.ward hr v hc hi ho hZ⟩

end StressTensor.IsingIII.WardCharge.Observable
end
