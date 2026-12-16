module

public import UniqueCFT.Conformal.Pressure.Average.Limit
public import UniqueCFT.Entropy.Pressure.Approximation.Domination

/-! Domination at opposite ends of a translation interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Approximation

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : TubeAxis H} {U : Flow (Motion H)} {M N : VonNeumannAlgebra H}
    {Ω ξ : H} {K s r : ℝ}

theorem dominated_orbit (Ω : H) {Z : H →L[ℂ] H} (hZ : Z ∈ M.commutant) :
    Dominated M Ω (Z Ω) ‖Z‖ := by
  intro X hX
  have he : X (Z Ω) = Z (X Ω) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hZ X hX) Ω
  rw [he]
  exact Z.le_opNorm _

theorem Dominated.smul (d : Dominated M Ω ξ K) (a : ℝ) :
    Dominated M Ω (a • ξ) (‖a‖ * K) := by
  intro X hX
  have he : X (a • ξ) = a • X ξ := (X.restrictScalars ℝ).map_smul _ _
  rw [he, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (d X hX) (norm_nonneg _)

theorem Dominated.push (d : Dominated M Ω ξ K) {W : Motion H} (hw : W Ω = Ω) :
    Dominated (conjugate W M) Ω (W ξ) K := by
  intro X hX
  have he := d _ (mem_conjugate.mp hX)
  change ‖W.symm (X (W ξ))‖ ≤ K * ‖W.symm (X (W Ω))‖ at he
  rwa [W.symm.norm_map, W.symm.norm_map, hw] at he

theorem dominated_average (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
    (hr : 0 < r) (d : ∀ t ∈ Icc 0 r, Dominated M Ω (U t ξ) K) :
    Dominated M Ω (average U r ξ) K := by
  intro X hX
  have he : ‖∫ t in (0 : ℝ)..r, X (U t ξ)‖ ≤ K * ‖X Ω‖ * |r-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hr.le] at ht
    exact d t (Ioc_subset_Icc_self ht) X hX
  have hm : X (r • average U r ξ) = r • X (average U r ξ) :=
    (X.restrictScalars ℝ).map_smul _ _
  rw [X.intervalIntegral_comp_comm ((continuous_orbit h ξ).intervalIntegrable _ _),
    ← mul_average hr, hm, norm_smul, Real.norm_eq_abs, sub_zero, abs_of_pos hr,
    mul_comm (K * ‖X Ω‖)] at he
  exact le_of_mul_le_mul_left he hr

theorem Dominated.left (d : Dominated M.commutant Ω ξ K) (h : HST M Ω U A) (hr : 0 < r) :
    Dominated M.commutant Ω (average U r ξ) K := by
  refine dominated_average h.positive hr fun t ht => (d.push (h.fix t)).mono ?_
  rw [← conjugate_commutant]
  intro X hX
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY =>
    VonNeumannAlgebra.mem_commutant_iff.mp hX Y (h.half t ht.1 hY)

theorem Dominated.right (d : Dominated M Ω ξ K) (h : HST M Ω U A)
    (hr : 0 < r) (hrs : r ≤ s) :
    Dominated (conjugate (U s) M) Ω (average U r ξ) K := by
  refine dominated_average h.positive hr fun t ht => (d.push (h.fix t)).mono ?_
  have he : U s = U t * U (s-t) := by rw [← U.add, add_sub_cancel]
  rw [he, conjugate_mul]
  exact conjugate_mono _ (h.half _ (sub_nonneg.mpr (ht.2.trans hrs)))

end UniqueCFT.Entropy.Pressure.Approximation
end
