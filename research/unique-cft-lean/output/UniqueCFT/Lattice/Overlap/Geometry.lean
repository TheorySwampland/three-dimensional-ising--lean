module

public import UniqueCFT.Lattice.Overlap.Input
public import QFTModel.Ising3D.Definition

/-! Interaction ranges from the physical support of two report arrays.
The comparison of charts is needed only on the region supporting the
readouts. Both the model and the input may move a point by one spacing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical RealInnerProductSpace

variable {R T L M u : ℝ} {D I : Finset Site}
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {v : ↥D → B} {a : ↥I → B}
    {U : Set (Point 2)} {f g : Point 2 → Point 2}

/-- Supremum distance of two sites at a positive physical resolution. -/
theorem physical_lattice_distance (hR : 0 < R) (i j : Site) :
    ‖latticePoint R⁻¹ j - latticePoint R⁻¹ i‖ = (latticeRadius (j - i) : ℝ) / R := by
  have he : latticePoint R⁻¹ j - latticePoint R⁻¹ i = R⁻¹ • latticePoint 1 (j - i) := by
    ext k
    simp [latticePoint, mul_sub]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), latticeRadius_cast,
    div_eq_inv_mul]

/-- A nonzero cross pairing has a common location in the two cells. -/
def CommonCell (v : ↥D → B) (a : ↥I → B) (U : Set (Point 2))
    (f g : Point 2 → Point 2) (R T : ℝ) : Prop :=
  ∀ i k, ⟪v i, a k⟫ ≠ 0 → ∃ x ∈ U,
    ‖latticePoint R⁻¹ i.val - f x‖ ≤ R⁻¹ ∧ ‖latticePoint T⁻¹ k.val - g x‖ ≤ T⁻¹

/-- A pairing represented by a spatial integral gives a witness in
the essential supports, so null boundaries do not matter. -/
theorem commonCell_of_inner {μ : Measure (Point 2)}
    {P : ↥D → Point 2 → ℝ} {Q : ↥I → Point 2 → ℝ}
    (hinner : ∀ i k, ⟪v i, a k⟫ = ∫ x, P i x * Q k x ∂μ)
    (hP : ∀ i, ∀ᵐ x ∂μ, P i x ≠ 0 → x ∈ U ∧ ‖latticePoint R⁻¹ i.val - f x‖ ≤ R⁻¹)
    (hQ : ∀ k, ∀ᵐ x ∂μ, Q k x ≠ 0 → ‖latticePoint T⁻¹ k.val - g x‖ ≤ T⁻¹) :
    CommonCell v a U f g R T := by
  intro i k hik
  rw [hinner] at hik
  obtain ⟨x, hx, hp, hq⟩ :=
    ((frequently_ae_ne_zero_of_integral_ne_zero hik).and_eventually
      ((hP i).and (hQ k))).exists
  have hv := hp (left_ne_zero_of_mul hx)
  exact ⟨x, hv.1, hv.2, hq (right_ne_zero_of_mul hx)⟩

private theorem distance_of_rounding {b d : ℝ} {x y i j : Point 2}
    (hi : ‖i - x‖ ≤ b) (hj : ‖j - y‖ ≤ b) (hxy : ‖y - x‖ ≤ d) :
    ‖j - i‖ ≤ 2 * b + d := by
  have h := norm_sub_le_norm_sub_add_norm_sub j y i
  have h' := norm_sub_le_norm_sub_add_norm_sub y x i
  rw [norm_sub_rev x i] at h'
  linarith only [hi, hj, hxy, h, h']

/-- Physical chart control implies all grid interaction ranges with
one numerical constant, independent of the relative resolution. -/
theorem CommonCell.interactionRange (h : CommonCell v a U f g R T)
    (hM : 0 ≤ M) (hfg : ∀ x ∈ U, ∀ y ∈ U, ‖g y - g x‖ ≤ M * ‖f y - f x‖)
    (hL : 2 + 4 * M ≤ L) (hu : 0 < u) (hR : 1 ≤ u * R) (hT : 1 ≤ u * T) :
    InteractionRange v a (u * R) (L * (u * T)) := by
  have hR' := pos_of_mul_pos_right (zero_lt_one.trans_le hR) hu.le
  have hT' := pos_of_mul_pos_right (zero_lt_one.trans_le hT) hu.le
  have hr : R⁻¹ ≤ u := by rw [← one_div]; exact (div_le_iff₀ hR').mpr hR
  have ht : T⁻¹ ≤ u := by rw [← one_div]; exact (div_le_iff₀ hT').mpr hT
  intro i j hij k l hik hjl
  obtain ⟨x, hx, hix, hkx⟩ := h i k hik
  obtain ⟨y, hy, hjy, hly⟩ := h j l hjl
  have hd : ‖latticePoint R⁻¹ j.val - latticePoint R⁻¹ i.val‖ ≤ 2 * u := by
    rw [physical_lattice_distance hR', div_le_iff₀ hR', mul_assoc]
    exact hij
  have hfx : ‖f y - f x‖ ≤ 4 * u := by
    rw [norm_sub_rev] at hix hjy
    exact (distance_of_rounding hix hjy hd).trans (by linarith)
  have hg := (hfg x hx y hy).trans (mul_le_mul_of_nonneg_left hfx hM)
  have hd' := distance_of_rounding hkx hly hg
  rw [physical_lattice_distance hT'] at hd'
  rw [← mul_assoc, ← div_le_iff₀ hT']
  exact hd'.trans (by linarith only [ht, mul_le_mul_of_nonneg_right hL hu.le])

end UniqueCFT.Overlap
end
