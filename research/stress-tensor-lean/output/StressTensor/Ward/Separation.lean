module

public import StressTensor.Ward.Restriction
public import StressTensor.Ward.Polynomial

/-! Exact removal of detector noise from exterior magnetic legs. The
local observable can use both noises and need not be a polynomial. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open scoped RealInnerProductSpace
open StressTensor.Affine (Space)

theorem polynomial_congr_inner {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq ι] (q : ι → V) {x y : V} (h : ∀ i, ⟪q i, x⟫ = ⟪q i, y⟫) (J : Finset ι) :
    polynomial q J x = polynomial q J y := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · subst J
      simp only [polynomial_empty]
    have hs := Finset.erase_ssubset hJ.choose_spec
    simp only [polynomial_step q hJ, h, ih _ hs]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset j _) hs)]

variable {D E : Finset Site}

def mask (D E : Finset Site) := Finset.univ.filter fun i : ↥D => i.val ∈ E

theorem refresh_preserving (D E : Finset Site) :
    MeasurePreserving (fun p : Noise D × Space D =>
      (Affine.select (mask D E) p.1.1 p.2, p.1.2))
      ((noise D).prod (stdGaussian (Space D))) (noise D) := by
  let γ := stdGaussian (Space D)
  have hp : MeasurePreserving (fun p : Noise D × Space D => ((p.1.1, p.2), p.1.2))
      ((γ.prod γ).prod γ) ((γ.prod γ).prod γ) :=
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc γ γ γ)).comp
      (((MeasurePreserving.id γ).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc γ γ γ))
  exact ((Affine.select_preserving _).prod (MeasurePreserving.id γ)).comp hp

theorem select_inside (h : E ⊆ D) (x y : Space D) :
    restriction h (Affine.select (mask D E) x y) = restriction h x := by
  ext i
  simp [mask, i.property]

theorem select_outside {q : Space D} (hq : ∀ i : ↥D, i.val ∈ E → q i = 0) (x y : Space D) :
    ⟪q, Affine.select (mask D E) x y⟫ = ⟪q, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ E
  · rw [hq i hi, inner_zero_left, inner_zero_left]
  · simp [mask, hi]

theorem independent_noise (h : E ⊆ D)
    {U : Noise E → ℝ} {W : Space D → ℝ} (hU : Measurable U) (hW : Measurable W)
    (hout : ∀ x y, W (Affine.select (mask D E) x y) = W y) :
    (∫ w, U (restrictNoise h w) * W w.1 ∂noise D) =
      (∫ t, U t ∂noise E) * ∫ y, W y ∂stdGaussian (Space D) := by
  let T (p : Noise D × Space D) := (Affine.select (mask D E) p.1.1 p.2, p.1.2)
  have hp : MeasurePreserving T ((noise D).prod (stdGaussian (Space D))) (noise D) :=
    refresh_preserving D E
  have hr := restrictNoise_preserving h
  have hm : Measurable (fun w : Noise D => U (restrictNoise h w) * W w.1) :=
    (hU.comp hr.measurable).mul (hW.comp measurable_fst)
  have hu : (∫ w, U (restrictNoise h w) ∂noise D) = ∫ t, U t ∂noise E := by
    rw [← hr.map_eq, integral_map hr.measurable.aemeasurable hU.aestronglyMeasurable]
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [T, hout, restrictNoise, select_inside h]
  exact (integral_prod_mul (U ∘ restrictNoise h) W).trans (congrArg (· * _) hu)

theorem denoise_outside {ι : Type*} [DecidableEq ι] (h : E ⊆ D)
    {U : Noise E → ℝ} (hU : Measurable U) (q : ι → Space D)
    (hq : ∀ i (x : ↥D), x.val ∈ E → q i x = 0) (J : Finset ι) (s : Space D) :
    (∫ w, U (restrictNoise h w) * polynomial q J (w.1 + s) ∂noise D) =
      (∫ t, U t ∂noise E) * ∏ i ∈ J, ⟪q i, s⟫ := by
  have hw := polynomial_wick q J
  have hm : Measurable (fun y => polynomial q J (y + s)) :=
    hw.cont.measurable.comp (measurable_id.add measurable_const)
  rw [independent_noise h hU hm, hw.recover]
  intro x y
  refine polynomial_congr_inner q (fun i => ?_) _
  rw [inner_add_right, inner_add_right, select_outside (hq i)]

end StressTensor.Ward
end
