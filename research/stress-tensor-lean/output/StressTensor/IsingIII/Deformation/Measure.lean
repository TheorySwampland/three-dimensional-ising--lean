module

public import StressTensor.IsingIII.Deformation.Basic
import UniqueCFT.Conformal.Probe.Geometry
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Change variables in all coordinates of a finite configuration at
once. The derivative is block diagonal with one copy of the spatial
derivative at each point. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {n : ℕ}

/-- The joint absolute Jacobian is the product of the spatial ones.
Integrability is transported together with the integral identity. -/
theorem Change.integral_config (F : Change) {G : Config 2 n → ℝ}
    (hi : Integrable G volume) :
    Integrable (fun x : Config 2 n =>
      (∏ i, |(fderiv ℝ F.φ (x i)).det|) * G (F.φ ∘ x)) volume ∧
    (∫ x : Config 2 n, (∏ i, |(fderiv ℝ F.φ (x i)).det|) * G (F.φ ∘ x)) =
      ∫ y, G y := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  let φ := fun x : Config 2 n => F.φ ∘ x
  let D := fun x : Config 2 n => ContinuousLinearMap.piMap (fun i => fderiv ℝ F.φ (x i))
  have hd : ∀ x ∈ Set.univ, HasFDerivWithinAt φ (D x) Set.univ x := by
    intro x _
    apply HasFDerivAt.hasFDerivWithinAt
    exact hasFDerivAt_pi.mpr fun i =>
      (F.smooth.differentiable (by simp) (x i)).hasFDerivAt.comp x
        (f := fun y : Config 2 n => y i) (hasFDerivAt_apply i x)
  have hinj : Set.InjOn φ Set.univ :=
    fun _ _ _ _ h => funext fun i => F.φ.injective (congrFun h i)
  have he : φ '' Set.univ = Set.univ := Set.image_univ_of_surjective
    (fun y => ⟨F.φ.symm ∘ y, funext fun i => F.φ.apply_symm_apply (y i)⟩)
  have hj := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    MeasurableSet.univ hd hinj G
  have hm := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ hd hinj G
  rw [he, integrableOn_univ, integrableOn_univ] at hj
  rw [he, setIntegral_univ, setIntegral_univ] at hm
  simpa only [D, φ, UniqueCFT.Probe.det_coordinates, Finset.abs_prod, smul_eq_mul]
    using And.intro (hj.mp hi) hm.symm

end StressTensor.IsingIII.Deformation
