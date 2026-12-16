module

public import UniqueCFT.Analysis.Modular.Minimizer
public import UniqueCFT.Analysis.Modular.Complement
public import UniqueCFT.Analysis.Modular.BoundedProjection

/-! The smoothed resolvent of the modular operator sends an algebra
vacuum vector to another bounded algebra vacuum vector. The bound
is uniform over the entire positive parameter axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {A B : E →L[ℂ] E} {q : ℝ}

/-- One projection gives the first factor with the complementary
coordinate 1-C and a commutant representative. -/
theorem complement_vector (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hA : A ∈ M)
    (ha : IsSelfAdjoint A) :
    ∃ B ∈ M.commutant, ‖B‖ ≤ ‖A‖ ∧ B Ω = (1 - transform (standard h h')) (A Ω) := by
  have hh : Cyclic M.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  have hm : A ∈ M.commutant.commutant := by rwa [VonNeumannAlgebra.commutant_commutant]
  obtain ⟨B,hB,_,hb,he⟩ := transform_commutant h' hh hm ha
  refine ⟨(1/2 : ℂ) • B, M.commutant.toStarSubalgebra.smul_mem hB _, ?_, ?_⟩
  · rw [norm_smul]
    norm_num
    linarith [norm_nonneg A]
  · rw [smul_apply, he, transform_one_sub, standard_commutant h h' hh, ← Complex.coe_smul, smul_smul]
    norm_num

/-- The scalar resolvent multiplier. -/
def weighted (q s : ℝ) : ℝ := (s + q^2 * (1-s))⁻¹

theorem weighted_pos (hq : 0 < q) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < s + q^2 * (1-s) := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, sub_zero]
    positivity
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs.2))

theorem weighted_cont (hq : 0 < q) :
    ContinuousOn (weighted q) (Set.Icc (0 : ℝ) 1) :=
  (show Continuous (fun s : ℝ => s + q^2 * (1-s)) by fun_prop).continuousOn.inv₀
    fun _ hs => (weighted_pos hq hs).ne'

variable (S : StandardSubspace E)

theorem weighted_inverse (hq : 0 < q) (x : E) :
    x = transform S (cfc (weighted q) (transform S) x) +
      q^2 • (cfc (weighted q) (transform S) x -
        transform S (cfc (weighted q) (transform S) x)) := by
  have ht := transform_selfAdjoint S
  have he : cfc (fun s : ℝ => s + q^2 * (1-s)) (transform S) =
      transform S + q^2 • (1 - transform S) := by
    conv_rhs => rw [← cfc_id ℝ _ ht, ← cfc_one ℝ _ ht]
    rw [← cfc_sub _ _ _ (by fun_prop) (by fun_prop), ← cfc_const_mul _ _ _ (by fun_prop),
      ← cfc_add _ _ _ (by fun_prop) (by fun_prop)]
    rfl
  have hm : (transform S + q^2 • (1 - transform S)) * cfc (weighted q) (transform S) = 1 := by
    rw [← he, ← cfc_mul _ _ _ (by fun_prop) ((weighted_cont hq).mono (spectrum_transform S))]
    refine (cfc_congr (g := (1 : ℝ → ℝ)) ?_).trans (cfc_one ℝ _ ht)
    intro s hs
    exact mul_inv_cancel₀ (weighted_pos hq (spectrum_transform S hs)).ne'
  have hv := DFunLike.congr_fun hm x
  rw [mul_apply_eq_comp, add_apply, smul_apply, sub_apply, one_apply_eq_self, one_apply_eq_self] at hv
  exact hv.symm

theorem weighted_multiplier (hq : 0 < q) :
    cfc (fun s : ℝ => q * s * (1-s) / (s + q^2 * (1-s))) (transform S) =
      q • (transform S * cfc (weighted q) (transform S) * (1 - transform S)) := by
  have ht := transform_selfAdjoint S
  have hw := (weighted_cont hq).mono (spectrum_transform S)
  have hc : ContinuousOn (fun s => id s * weighted q s) (spectrum ℝ (transform S)) :=
    continuousOn_id.mul hw
  conv_rhs => rw [← cfc_one ℝ _ ht]
  conv_rhs => rhs; rhs; rhs; rw [← cfc_id ℝ _ ht]
  conv_rhs => rhs; lhs; lhs; rw [← cfc_id ℝ _ ht]
  rw [← cfc_sub _ _ _ (by fun_prop) (by fun_prop), ← cfc_mul _ _ _ (by fun_prop) hw,
    ← cfc_mul _ _ _ hc (by fun_prop), ← cfc_const_mul _ _ _ (show ContinuousOn
      (fun x => id x * weighted q x * ((1 : ℝ → ℝ) x - id x)) _ from
        hc.mul (continuousOn_const.sub continuousOn_id))]
  apply cfc_congr
  intro s _
  simp only [id_eq, Pi.one_apply, weighted]
  ring

/-- Uniform operator control for a family of rational multipliers on
the bounded transform. No modular invariance of the algebra is assumed. -/
theorem resolvent_vector (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hA : A ∈ M)
    (ha : IsSelfAdjoint A) (hq : 0 < q) :
    ∃ X ∈ M, ‖X‖ ≤ ‖A‖ + 1 ∧ X Ω =
      cfc (fun s : ℝ => q * s * (1-s) / (s + q^2 * (1-s))) (transform (standard h h')) (A Ω) := by
  obtain ⟨B,hB,hb,he⟩ := complement_vector h h' hA ha
  have hr : ‖B‖ ≤ (‖A‖ + 1) / q * q := by rw [div_mul_cancel₀ _ hq.ne']; linarith
  obtain ⟨Y,hY,hy,hv⟩ := weighted_projection h h' hB hq (by positivity) hr
    (weighted_inverse (standard h h') hq (B Ω))
  refine ⟨(q : ℂ) • Y, M.toStarSubalgebra.smul_mem hY _, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hq.le]
    exact (mul_le_mul_of_nonneg_left hy hq.le).trans_eq (mul_div_cancel₀ _ hq.ne')
  · rw [smul_apply, Complex.coe_smul, hv, he, weighted_multiplier _ hq, smul_apply,
      mul_apply_eq_comp, mul_apply_eq_comp]

end UniqueCFT.Modular
end
