module

public import NonGaussianQFT.Deletion.DSSInfluence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Differentiating the finite-volume covariance along an arbitrary real
field gives the signed fourth-cumulant inequality at zero field. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

open Filter
open scoped Classical Topology

/-- The second derivative at a maximum is nonpositive. Otherwise the derivative
is positive immediately to the right, contradicting the mean value theorem. -/
private theorem second_nonpos_of_max {F G : ℝ → ℝ} {r : ℝ}
    (hF : ∀ t, HasDerivAt F (G t) t) (hG : HasDerivAt G r 0) (hmax : ∀ t, F t ≤ F 0) :
    r ≤ 0 := by
  have hlocal : IsLocalMax F 0 := Eventually.of_forall hmax
  have hzero := hlocal.hasDerivAt_eq_zero (hF 0)
  by_contra! hr
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope G 0 t :=
    (hG.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually_const_lt hr
  obtain ⟨t, ht, hpos⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF u).continuousAt
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope F G ht hc.continuousOn (fun u _ => hF u)
  have h : 0 < slope G 0 u := hpos hu
  rw [slope_def_field, hzero, sub_zero, he] at h
  exact (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax t)) (sub_nonneg.mpr ht.le))
    (sub_nonneg.mpr hu.1.le)).not_gt h

variable {V : Type*} [Fintype V]

/-- The linear observable conjugate to a signed field direction. -/
def fieldEnergy (a : V → ℝ) (σ : V → Bool) : ℝ := ∑ x, a x * sgn (σ x)

private theorem average_mul_fieldEnergy (J : V → V → ℝ) (a : V → ℝ)
    (f : (V → Bool) → ℝ) :
    average J 0 (fun σ => f σ * fieldEnergy a σ) =
      ∑ x, a x * average J 0 (fun σ => f σ * sgn (σ x)) := by
  simp only [average, fieldEnergy, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

private theorem average_fieldEnergy_zero (J : V → V → ℝ) (a : V → ℝ) :
    average J 0 (fieldEnergy a) = 0 := by
  have h := average_mul_fieldEnergy J a (fun _ => 1)
  simp only [one_mul] at h
  change _ = ∑ x, a x * mean J 0 x at h
  simpa only [mean_zero, mul_zero, Finset.sum_const_zero] using h

private theorem hasDerivAt_mass_smul (J : V → V → ℝ) (a : V → ℝ)
    (σ : V → Bool) (t : ℝ) :
    HasDerivAt (fun u : ℝ => mass J (u • a) σ) (mass J (t • a) σ * fieldEnergy a σ) t := by
  unfold mass
  apply HasDerivAt.exp
  have h (x : V) : HasDerivAt (fun u : ℝ => (u • a) x * sgn (σ x)) (a x * sgn (σ x)) t := by
    exact (((hasDerivAt_id' t).mul_const (a x)).mul_const (sgn (σ x))).congr_deriv (by simp)
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => h x)).const_add _

/-- First variation of a Gibbs average in the field direction `a`. -/
private def response (J : V → V → ℝ) (a : V → ℝ) (f : (V → Bool) → ℝ) (t : ℝ) : ℝ :=
  average J (t • a) (fun σ => f σ * fieldEnergy a σ) -
    average J (t • a) f * average J (t • a) (fieldEnergy a)

private theorem hasDerivAt_average_smul (J : V → V → ℝ) (a : V → ℝ)
    (f : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => average J (u • a) f) (response J a f t) t := by
  have hZ : HasDerivAt (fun u : ℝ => part J (u • a))
      (∑ σ, mass J (t • a) σ * fieldEnergy a σ) t :=
    HasDerivAt.fun_sum (fun σ _ => hasDerivAt_mass_smul J a σ t)
  have hN : HasDerivAt (fun u : ℝ => ∑ σ, mass J (u • a) σ * f σ)
      (∑ σ, mass J (t • a) σ * (f σ * fieldEnergy a σ)) t := by
    apply HasDerivAt.fun_sum
    intro σ _
    exact ((hasDerivAt_mass_smul J a σ t).mul_const (f σ)).congr_deriv (by ring)
  apply (hN.fun_div hZ (part_pos J (t • a)).ne').congr_deriv
  simp only [response, average]
  have hz := part_pos J (t • a)
  field_simp

private theorem hasDerivAt_response_zero (J : V → V → ℝ) (a : V → ℝ)
    (f : (V → Bool) → ℝ) :
    HasDerivAt (response J a f)
      (average J 0 (fun σ => f σ * fieldEnergy a σ * fieldEnergy a σ) -
        average J 0 f * average J 0 (fun σ => fieldEnergy a σ * fieldEnergy a σ)) 0 := by
  have h := (hasDerivAt_average_smul J a (fun σ => f σ * fieldEnergy a σ) 0).fun_sub
    ((hasDerivAt_average_smul J a f 0).fun_mul (hasDerivAt_average_smul J a (fieldEnergy a) 0))
  apply h.congr_deriv
  simp only [response, zero_smul, average_fieldEnergy_zero, mul_zero, sub_zero, zero_add]

/-- The second variation of a spin covariance is nonpositive at zero field.
The two product-rule terms containing a spin mean vanish by spin reversal. -/
theorem covariance_fieldEnergy_sq_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    (i j : V) (a : V → ℝ) :
    average J 0 (fun σ => sgn (σ i) * sgn (σ j) * fieldEnergy a σ * fieldEnergy a σ) -
      correlation J 0 i j * average J 0 (fun σ => fieldEnergy a σ * fieldEnergy a σ) ≤
      2 * average J 0 (fun σ => sgn (σ i) * fieldEnergy a σ) *
        average J 0 (fun σ => sgn (σ j) * fieldEnergy a σ) := by
  let f (x : V) (σ : V → Bool) := sgn (σ x)
  let p (σ : V → Bool) := f i σ * f j σ
  let F (t : ℝ) := correlation J (t • a) i j - mean J (t • a) i * mean J (t • a) j
  let G (t : ℝ) := response J a p t -
    (response J a (f i) t * mean J (t • a) j + mean J (t • a) i * response J a (f j) t)
  have hF (t) : HasDerivAt F (G t) t := (hasDerivAt_average_smul J a p t).fun_sub
    ((hasDerivAt_average_smul J a (f i) t).fun_mul (hasDerivAt_average_smul J a (f j) t))
  have hmax (t) : F t ≤ F 0 := by
    simp only [F, zero_smul, mean_zero, mul_zero, sub_zero]
    exact covariance_le_zero_field J hJ _ i j
  apply sub_nonpos.mp
  refine second_nonpos_of_max hF ?_ hmax
  have h := (hasDerivAt_response_zero J a p).fun_sub
    (((hasDerivAt_response_zero J a (f i)).fun_mul (hasDerivAt_average_smul J a (f j) 0)).fun_add
      ((hasDerivAt_average_smul J a (f i) 0).fun_mul (hasDerivAt_response_zero J a (f j))))
  apply h.congr_deriv
  have hz (x) : average J 0 (f x) = 0 := mean_zero J x
  simp only [response, zero_smul, average_fieldEnergy_zero, hz, mul_zero, zero_mul,
    sub_zero, zero_add, add_zero]
  simp only [p, f, correlation]
  ring

private theorem average_mul_fieldEnergy_sq (J : V → V → ℝ) (a : V → ℝ)
    (f : (V → Bool) → ℝ) :
    average J 0 (fun σ => f σ * fieldEnergy a σ * fieldEnergy a σ) =
      ∑ x, ∑ y, a x * a y * average J 0 (fun σ => f σ * (sgn (σ x) * sgn (σ y))) := by
  rw [average_mul_fieldEnergy J a (fun σ => f σ * fieldEnergy a σ)]
  apply Finset.sum_congr rfl
  intro x _
  have he : (fun σ => f σ * fieldEnergy a σ * sgn (σ x)) =
      fun σ => f σ * sgn (σ x) * fieldEnergy a σ := by
    funext σ
    ring
  rw [he, average_mul_fieldEnergy J a (fun σ => f σ * sgn (σ x)), Finset.mul_sum]
  simp only [mul_assoc]

/-- Coordinate expansion of the signed fourth-cumulant inequality.
Repeated labels and directed couplings are allowed. -/
theorem signed_fourth (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (i j : V) (a : V → ℝ) :
    (∑ x, ∑ y, a x * a y * (average J 0
      (fun σ => (sgn (σ i) * sgn (σ j)) * (sgn (σ x) * sgn (σ y))) -
      correlation J 0 i j * correlation J 0 x y)) ≤
      2 * (∑ x, a x * correlation J 0 i x) * (∑ x, a x * correlation J 0 j x) := by
  have h := covariance_fieldEnergy_sq_le J hJ i j a
  have hsq := average_mul_fieldEnergy_sq J a (fun _ => 1)
  simp only [one_mul] at hsq
  rw [average_mul_fieldEnergy_sq J a (fun σ => sgn (σ i) * sgn (σ j)), hsq,
    average_mul_fieldEnergy J a (fun σ => sgn (σ i)),
    average_mul_fieldEnergy J a (fun σ => sgn (σ j))] at h
  refine le_trans (le_of_eq ?_) h
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold correlation
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
end
