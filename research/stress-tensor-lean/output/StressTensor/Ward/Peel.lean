module

public import StressTensor.Ward.Single
public import StressTensor.Ward.NoiseLeg

/-! Integrate the entire exterior report conditionally on the spins.
Exactly one interior leg is allowed to share detector noise with the
increment. No independence is assumed between spin coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open StressTensor.Affine (Space)
open scoped RealInnerProductSpace

variable {D E : Finset Site} {b v w : Site → ℝ} {m : ℕ}

theorem disjoint_detector (hv : ∀ x ∈ E, v x = 0) (hw : ∀ x ∈ D, x ∉ E → w x = 0) :
    ⟪detector D b v, detector D b w⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : x.val ∈ E
  · rw [detector_apply,hv x.val h,zero_div,inner_zero_left]
  · rw [detector_apply D b w,hw x.val x.property h,zero_div,inner_zero_right]

theorem detector_inside (hd : E ⊆ D) (hw : ∀ x ∈ D, x ∉ E → w x = 0) (y : Space D) :
    ⟪detector D b w,y⟫ = ⟪detector E b w,restriction hd y⟫ := by
  let F (x : Site) := if hx : x ∈ D then (w x / b x) * (y ⟨x,hx⟩) else 0
  have he {S : Finset Site} (hs : S ⊆ D) :
      ⟪detector S b w,restriction hs y⟫ = ∑ i ∈ S, F i := by
    rw [PiLp.inner_apply, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Real.inner_apply, detector_apply, restriction_apply, F, dite_eq_left (hs x.property)]
  refine (he (Finset.Subset.refl D)).trans (Eq.trans ?_ (he hd).symm)
  exact (Finset.sum_subset hd (fun i hi hx => by simp [F,hw i hi hx])).symm

theorem peel_noise (hd : E ⊆ D) (U : Noise E → ℝ) (hU : Measurable U)
    (v : Fin m → Site → ℝ) (i : Fin m)
    (hi : ∀ x ∈ D, x ∉ E → v i x = 0) (hv : ∀ j, j ≠ i → ∀ x ∈ E, v j x = 0)
    (b : Site → ℝ) (hb : ∀ x ∈ D, b x ≠ 0) (σ : SpinConfiguration) :
    (∫ w, U (restrictNoise hd w) * observed D b v σ w ∂noise D) =
      (∫ w, U w * ⟪detector E b (v i),w.1 + Affine.rawSignal E b σ⟫ ∂noise E) *
        ∏ j ∈ Finset.univ.erase i, Contact.reading D (v j) σ := by
  let q := fun j => detector D b (v j)
  let S := Affine.rawSignal D b σ
  have ho (j : Fin m) (hj : j ≠ i) : ⟪q j,q i⟫ = 0 := disjoint_detector (hv j hj) hi
  obtain ⟨F,hF⟩ := peel ho Finset.univ
  let V (w : Noise E) := U w * ⟪detector E b (v i),w.1 + Affine.rawSignal E b σ⟫
  have hm : Measurable V := hU.mul (by fun_prop)
  have hn : Measurable (fun y => F (y+S)) :=
    hF.wick.cont.measurable.comp (measurable_id.add measurable_const)
  have he (w : Noise D) : U (restrictNoise hd w) * observed D b v σ w =
      V (restrictNoise hd w) * F (w.1 + S) := by
    change _ * polynomial q Finset.univ (w.1 + S) = _
    rw [hF.factor (Finset.mem_univ i), ← mul_assoc]
    exact congrArg (· * _) (congrArg (U (restrictNoise hd w) * ·)
      (detector_inside hd hi (w.1 + S)))
  have hout (x y : Space D) : F (Affine.select (mask D E) x y + S) = F (y + S) := by
    refine hF.reads _ _ (fun j hj => ?_)
    rw [inner_add_right,inner_add_right]
    refine congrArg (· + _) (select_outside ?_ _ _)
    intro p hp
    simp only [q,detector_apply,hv j (Finset.mem_erase.mp hj).1 p.val hp,zero_div]
  simp_rw [he]
  rw [independent_noise hd hm hn hout,hF.wick.recover]
  simp only [q,S,detector_inner D b _ hb,V]

end StressTensor.Ward
end
