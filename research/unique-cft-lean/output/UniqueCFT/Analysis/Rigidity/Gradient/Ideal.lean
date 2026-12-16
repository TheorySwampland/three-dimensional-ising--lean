module

public import UniqueCFT.Analysis.Rigidity.Arc.Approximation
public import UniqueCFT.Analysis.Rigidity.Arc.Bound
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A single linear relation with analytic coefficients is enough
to descend membership in any extended ideal. Applied to the Jacobian
power, this controls a strictly lower power of the function. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPolynomial Filter

variable {R σ ι : Type} [CommRing R] {u : R →+* MvPowerSeries σ ℂ}

theorem PreservesConstants.mem_ideal (hu : PreservesConstants u)
    (I : Ideal R) (x : R) (h : u x ∈ I.map u) : x ∈ I := by
  classical
  obtain ⟨s,hs,c,hc⟩ :=
    (Submodule.mem_span_image_iff_exists_fun (MvPowerSeries σ ℂ) (v := u)
      (s := (I : Set R))).mp h
  let P : Unit → MvPolynomial s R := fun _ => (∑ i : s, X i * C i.val) - C x
  have he (j : Unit) : eval₂Hom u c (P j) = 0 := by
    simp only [P,map_sub,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X']
    exact sub_eq_zero.mpr hc
  obtain ⟨y,_,hy⟩ := hu P c he
  have hxy := hy ()
  simp only [P,map_sub,map_sum,map_mul,eval_C,eval_X,sub_eq_zero] at hxy
  rw [← hxy]
  exact I.sum_mem (fun i _ => I.mul_mem_left _ (hs i.property))

theorem PreservesConstants.mem_power (hu : PreservesConstants u)
    (b : ι → R) (x : R) (n : ℕ)
    (h : u x ^ n ∈ (Ideal.span (Set.range (u ∘ b)))^(n+1)) :
    x ^ n ∈ (Ideal.span (Set.range b))^(n+1) := by
  apply hu.mem_ideal
  rw [map_pow,Ideal.map_pow,Ideal.map_span,← Set.range_comp]
  exact h

theorem BoundedImage.gradient_power {E : Type*} {l : Filter E} {φ : R →+* Germ l ℂ}
    (g : BoundedImage φ) {m : E → ℝ} {v : E → ℂ} {b : ι → R} {x : R} {n : ℕ}
    (hx : φ x = ↑v) (hb : ∀ i, b i ∈ g.control m) (hm : ∀ y, 0 ≤ m y)
    (hp : x ^ n ∈ (Ideal.span (Set.range b))^(n+1)) :
    ∃ C > (0:ℝ), ∀ᶠ y in l, ‖v y‖ ^ n ≤ C*(m y)^(n+1) := by
  have hi : Ideal.span (Set.range b) ≤ g.control m := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hb i
  have he : φ (x^n) = ↑(v^n) := by rw [map_pow,hx,Germ.coe_pow]
  obtain ⟨C,hC,h⟩ := g.estimate he (g.control_pow hi (n+1) hp)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with y hy
  rwa [Pi.pow_apply,norm_pow,Pi.pow_apply,abs_of_nonneg (pow_nonneg (hm _) _)] at hy

end UniqueCFT.Rigidity.Arc
end
