module

public import StressTensor.IsingIII.DoubleCone.Boundary.Amplitude
public import StressTensor.IsingIII.DoubleCone.Boundary.Growth
public import StressTensor.IsingIII.DoubleCone.Boundary.Parts

/-! Transfer the derivatives of a holomorphic kernel to compact test
functions in the real integration coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open Filter Set MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Config 2 n)} {b e s : ℝ} {Z : Param n → ComplexConfig 2 n}
    {F : ComplexConfig 2 n → ℂ}

variable {H : Param n → ℂ} {v : Param n} {r : Param n → ℝ}
    {c : Index n → Param n → ℂ}

theorem lifted_chain (p : Param n) (hZ : DifferentiableAt ℝ Z p)
    (hF : DifferentiableAt ℂ F (Z p))
    (hv : fderiv ℝ Z p v = r p • ∑ i, c i p • fderiv ℝ Z p (along i)) :
    fderiv ℝ (F ∘ Z) p v =
      (r p : ℂ) * ∑ i, c i p * fderiv ℝ (F ∘ Z) p (along i) := by
  have he (u : Param n) : fderiv ℝ (F ∘ Z) p u = fderiv ℂ F (Z p) (fderiv ℝ Z p u) :=
    DFunLike.congr_fun (((hF.hasFDerivAt.restrictScalars ℝ).comp p hZ.hasFDerivAt).fderiv) u
  simp only [he, hv, ← Complex.coe_smul, map_smul, map_sum, smul_eq_mul]

private theorem slice_regular (he : e ∈ Ioc 0 b) (hs : s ∈ Icc (0 : ℝ) 1)
    (hH : ∀ p ∈ interiorBox K b, ContDiffAt ℝ 1 H p) {x : Config 2 n} (hx : x ∈ K) :
    ContDiffAt ℝ 1 (fun y => H (e, s, y)) x :=
  (hH (e,s,x) ⟨he,hs,hx⟩).comp x (f := fun y => (e,s,y)) (by fun_prop)

theorem slice_integrable (hK : IsCompact K) (he : e ∈ Ioc 0 b) (hs : s ∈ Icc (0 : ℝ) 1)
    (hH : ∀ p ∈ interiorBox K b, ContDiffAt ℝ 1 H p) (A : Amplitude K b) :
    Integrable (fun x => H (e, s, x) * A.val (e, s, x)) volume := by
  refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
    (ContinuousOn.integrableOn_compact hK ?_)
  · intro x hx
    by_contra hn
    exact hx (mul_eq_zero_of_right _ (A.support _ hn))
  · intro x hx
    exact ((slice_regular he hs hH hx).continuousAt.mul
      (A.slice hK ⟨he.1.le, he.2⟩ hs).continuous.continuousAt).continuousWithinAt

/-- Integration by parts is legitimate despite possible singularities
off the compact support. -/
theorem coordinate_parts (hK : IsCompact K) (he : e ∈ Ioc 0 b) (hs : s ∈ Icc (0 : ℝ) 1)
    (hH : ∀ p ∈ interiorBox K b, ContDiffAt ℝ 1 H p) (A : Amplitude K b) (i : Index n) :
    Integrable (fun x => fderiv ℝ H (e,s,x) (along i) * A.val (e,s,x)) volume ∧
    (∫ x, fderiv ℝ H (e,s,x) (along i) * A.val (e,s,x)) =
      -(∫ x, H (e,s,x) * (A.diff hK (along i)).val (e,s,x)) := by
  have eh : (fun x => fderiv ℝ (fun y => H (e,s,y)) x (axis i) * A.val (e,s,x)) =
      (fun x => fderiv ℝ H (e,s,x) (along i) * A.val (e,s,x)) := by
    funext x
    by_cases hx : x ∈ K
    · rw [slice_deriv ((hH _ ⟨he,hs,hx⟩).differentiableAt one_ne_zero)]
    · rw [A.support _ hx, mul_zero, mul_zero]
  have ea : (fun x => fderiv ℝ (fun y => A.val (e,s,y)) x (axis i)) =
      (fun x => (A.diff hK (along i)).val (e,s,x)) := by
    funext x
    have ha : DifferentiableAt ℝ A.val (e,s,x) := by
      by_cases hx : x ∈ K
      · exact (A.smooth _ ⟨⟨he.1.le, he.2⟩, hs, hx⟩).differentiableAt (by simp)
      · exact (differentiableAt_const (𝕜 := ℝ) (0 : ℂ)).congr_of_eventuallyEq (A.outside hK _ hx)
    exact slice_deriv ha i
  have hp := parts hK (A.slice hK ⟨he.1.le, he.2⟩ hs)
    (fun x hx => A.support _ hx) (f := fun y => H (e,s,y))
    (fun _ hx => slice_regular he hs hH hx) (axis i)
  rw [eh] at hp
  refine ⟨hp.1, hp.2.2.trans ?_⟩
  exact congrArg (fun f : Config 2 n → ℂ => -(∫ x, H (e,s,x) * f x)) ea

#check @lifted_chain
#print axioms lifted_chain
#check @slice_integrable
#print axioms slice_integrable
#check @coordinate_parts
#print axioms coordinate_parts

end StressTensor.IsingIII.DoubleCone.Boundary
end
