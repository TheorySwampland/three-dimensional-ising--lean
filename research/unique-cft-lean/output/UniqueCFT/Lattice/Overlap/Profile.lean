module

public import UniqueCFT.Lattice.Overlap.Geometry
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Deterministic hypotheses for finite arrays in a common spatial
L² realization. A cell is described by its image in chart coordinates.
No differentiability or geometric regularity of its boundary is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {R T M A : ℝ} {μ : Measure (Point 2)}
    {U : Set (Point 2)} {f g : Point 2 → Point 2}
    {D I : Finset Site} {P : ↥D → Point 2 → ℝ} {Q : ↥I → Point 2 → ℝ}

/-- Each active position maps to within one lattice spacing of its
selected site. Only the nonzero part of the profile needs to lie in U. -/
def CellSupport (μ : Measure (Point 2)) (U : Set (Point 2)) (f : Point 2 → Point 2)
    (R : ℝ) (P : ↥D → Point 2 → ℝ) : Prop :=
  ∀ i, ∀ᵐ x ∂μ, P i x ≠ 0 → x ∈ U ∧ ‖latticePoint R⁻¹ i.val - f x‖ ≤ R⁻¹

/-- The support of every site is essentially contained in one small
physical cube. Its center need not be a lattice point. -/
theorem CellSupport.ball (h : CellSupport μ U f R P) (hM : 0 ≤ M)
    (hf : ∀ x ∈ U, ∀ y ∈ U, ‖y - x‖ ≤ M * ‖f y - f x‖) (i : ↥D) :
    ∃ z : Point 2, ∀ᵐ x ∂μ, P i x ≠ 0 → x ∈ Metric.closedBall z (2 * M / R) := by
  by_cases he : ∀ᵐ x ∂μ, P i x = 0
  · exact ⟨0, he.mono fun _ hx hn => False.elim (hn hx)⟩
  obtain ⟨z, hz, hz'⟩ := ((Filter.not_eventually.mp he).and_eventually (h i)).exists
  obtain ⟨hzu, hzd⟩ := hz' hz
  refine ⟨z, (h i).mono fun x hx hne => ?_⟩
  obtain ⟨hxu, hxd⟩ := hx hne
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply (hf z hzu x hxu).trans
  have hgap := norm_sub_le_norm_sub_add_norm_sub (f x) (latticePoint R⁻¹ i.val) (f z)
  rw [norm_sub_rev (f x) (latticePoint R⁻¹ i.val)] at hgap
  apply (mul_le_mul_of_nonneg_left (hgap.trans (add_le_add hxd hzd)) hM).trans_eq
  ring

/-- Volume of one physical cube times the squared field amplitude.
This is the constant multiplying the reciprocal susceptibility. -/
def profileCost (M A : ℝ) : ℝ := (4 * M) ^ 3 * A ^ 2

theorem CellSupport.square_le (h : CellSupport μ U f R P) (hR : 0 < R)
    (hm : μ ≤ volume) (hM : 0 ≤ M)
    (hf : ∀ x ∈ U, ∀ y ∈ U, ‖y - x‖ ≤ M * ‖f y - f x‖)
    (hA : ∀ i, ∀ᵐ x ∂μ, |P i x| ≤ A / Real.sqrt (axialCorrelation ν ⌊R⌋₊)) (i : ↥D) :
    (∫ x, P i x ^ 2 ∂μ) ≤ profileCost M A / varianceScale ν R := by
  obtain ⟨z, hz⟩ := h.ball hM hf i
  let S := Metric.closedBall z (2 * M / R)
  let B := A / Real.sqrt (axialCorrelation ν ⌊R⌋₊)
  have hs : MeasurableSet S := measurableSet_closedBall
  have hvol : μ S ≤ ENNReal.ofReal ((2 * (2 * M / R)) ^ 3) := by
    apply (hm S).trans_eq
    rw [Real.volume_pi_closedBall z (by positivity), Fintype.card_fin]
  have hfin : μ S ≠ ⊤ := (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hi : Integrable (S.indicator (fun _ => B ^ 2)) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hfin)
  calc
    _ ≤ ∫ x, S.indicator (fun _ => B ^ 2) x ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
      filter_upwards [hz, hA i] with x hx hax
      by_cases he : P i x = 0
      · rw [he, zero_pow (by decide : 2 ≠ 0)]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
      rw [Set.indicator_of_mem (hx he)]
      exact sq_le_sq.mpr (hax.trans (le_abs_self _))
    _ = μ.real S * B ^ 2 := by rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
    _ ≤ (2 * (2 * M / R)) ^ 3 * B ^ 2 := by
      have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
      rw [ENNReal.toReal_ofReal (by positivity)] at hb
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = _ := by
      unfold B profileCost varianceScale
      rw [div_pow A, Real.sq_sqrt (axial_pos ν R).le]
      have hp := axial_pos ν R
      field_simp
      ring

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {v : ↥D → B} {a : ↥I → B} {E : B →ₗᵢ[ℝ] Lp ℝ 2 μ}

/-- All Gram entries are determined by the representatives in the
physical observation region, also after adding extra noise directions. -/
theorem inner_profiles {x y : B} {p q : Point 2 → ℝ}
    (hx : ⇑(E x) =ᵐ[μ] p) (hy : ⇑(E y) =ᵐ[μ] q) :
    ⟪x, y⟫ = ∫ z, p z * q z ∂μ := by
  rw [← E.inner_map_map, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, hy] with z hx' hy'
  rw [Real.inner_apply, hx', hy']

theorem CellSupport.dose (h : CellSupport μ U f R P) (hR : 0 < R)
    (hm : μ ≤ volume) (hM : 0 ≤ M)
    (hf : ∀ x ∈ U, ∀ y ∈ U, ‖y - x‖ ≤ M * ‖f y - f x‖)
    (hA : ∀ i, ∀ᵐ x ∂μ, |P i x| ≤ A / Real.sqrt (axialCorrelation ν ⌊R⌋₊))
    (hv : ∀ i, ⇑(E (v i)) =ᵐ[μ] P i) (i : ↥D) :
    ‖v i‖ ^ 2 ≤ profileCost M A / varianceScale ν R := by
  rw [← real_inner_self_eq_norm_sq, inner_profiles (hv i) (hv i)]
  simpa only [sq] using h.square_le hR hm hM hf hA i

theorem CellSupport.common (h : CellSupport μ U f R P) (h' : CellSupport μ U g T Q)
    (hv : ∀ i, ⇑(E (v i)) =ᵐ[μ] P i) (ha : ∀ k, ⇑(E (a k)) =ᵐ[μ] Q k) :
    CommonCell v a U f g R T :=
  commonCell_of_inner (fun i k => inner_profiles (hv i) (ha k)) h
    (fun k => (h' k).mono fun _ hk hn => (hk hn).2)

end UniqueCFT.Overlap
end
