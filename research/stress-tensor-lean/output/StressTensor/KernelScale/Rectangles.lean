module

public import StressTensor.KernelScale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import UniqueCFT.Field.Coupling.LocalUnion
import UniqueCFT.Entropy.Kosaki.ProductTotal
import UniqueCFT.Entropy.Planar.Total

/-! Two consequences of the closed-space interpretation. Projection onto
a magnetic record preserves a uniform bound. Rectangle tests determine
a record measurable on the union, with no independence assumption. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Coupling (localField localField_le localField_union)
open UniqueCFT.Entropy.Planar (intersections generate_intersections pi_intersections)
open UniqueCFT.Entropy.Kosaki (setIntegral_zero_of_pi)

variable {μ : FieldLaw} {U W : Set (Point 2)}

theorem projection_condExp (v : Lp ℝ 2 μ.toMeasure) :
    (space μ U).starProjection v =ᵐ[μ.toMeasure] μ.toMeasure[v | localField U] := by
  have h := (Lp.memLp v).condExpL2_ae_eq_condExp (𝕜 := ℝ) (localField_le U)
  rw [Lp.toLp_coeFn] at h
  exact h

theorem projection_bound {C : ℝ} {v : Lp ℝ 2 μ.toMeasure}
    (h : ∀ᵐ ω ∂μ.toMeasure, |v ω| ≤ C) :
    ∀ᵐ ω ∂μ.toMeasure, |(space μ U).starProjection v ω| ≤ C := by
  filter_upwards [projection_condExp (U := U) v,
    ae_bdd_abs_condExp_of_ae_bdd_abs (m := localField U) h] with ω hω hb
  rwa [hω]

theorem local_zero_of_rectangles (hu : IsOpen U) (hw : IsOpen W) (hd : Disjoint U W)
    {y : Lp ℝ 2 μ.toMeasure} (hy : y ∈ space μ (U ∪ W))
    (h : ∀ s, MeasurableSet[localField U] s → ∀ t, MeasurableSet[localField W] t →
      (∫ ξ in s ∩ t, y ξ ∂μ.toMeasure) = 0) : y = 0 := by
  have hi := (Lp.memLp y).integrable (by norm_num)
  have hm := localField_le (U ∪ W)
  have hg : MeasurableSpace.generateFrom (intersections (localField U) (localField W)) =
      localField (U ∪ W) := by rw [generate_intersections, localField_union hu hw hd]
  have hz := setIntegral_zero_of_pi hi hm hg pi_intersections
    ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, Set.inter_univ _⟩
    (by rintro _ ⟨s,t,hs,ht,rfl⟩; exact h s hs t ht)
  apply Lp.ext
  exact (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero' ℝ hm y (by norm_num) (by norm_num)
    (fun _ _ _ => hi.integrableOn) (fun _ hs _ => hz _ hs)
    (mem_lpMeas_iff_aestronglyMeasurable.mp hy)).trans (Lp.coeFn_zero ℝ 2 μ.toMeasure).symm

theorem eq_zero_of_rectangles (hu : IsOpen U) (hw : IsOpen W) (hd : Disjoint U W)
    (ht : space μ (U ∪ W) = ⊤) {y : Lp ℝ 2 μ.toMeasure}
    (h : ∀ s, MeasurableSet[localField U] s → ∀ t, MeasurableSet[localField W] t →
      (∫ ξ in s ∩ t, y ξ ∂μ.toMeasure) = 0) : y = 0 :=
  local_zero_of_rectangles hu hw hd (by rw [ht]; exact Submodule.mem_top) h

end StressTensor.KernelScale
end
